#!/usr/bin/env python3
"""
PlanLean v1.0 — Formal Architectural Floor Plan Verification Engine

A Lean 4-inspired declarative specification parser, DXF topological lifter,
computational-geometry proof engine, and counterexample visualizer for
verifying architectural floor plans across single and multiple stories.

Core Verification Domains:
  A. Circulation Continuity & Accessibility
     - Door portal grammar (Room<->Corridor, StairLanding<->Corridor, Corridor<->Corridor, etc.)
     - Door clear width & swing collision freedom (no shaft/column/wall clashes)
     - Continuous room accessibility from exterior entrances & vertical cores
     - Corridor passable clear width (morphological erosion bottleneck detection)
     - Cross-floor stair/elevator alignment, landing connectivity & TArch/GB/T 50104 notation
     - End-to-end multi-floor reachability from 1F Exterior to every upper-floor room
  B. Wall Continuity, Alignment & Enclosed Space Usability
     - No isolated floating wall segments (unless explicitly waived as SpecialConstruct)
     - No unclosed wall gaps (0.05..1.05 m) or dangling wall endpoints
     - Clean junctions (no wall overshoots, collinear misalignments, or shaft intrusions)
     - Enclosed space usability (minimum area & maximum inscribed circle diameter)
     - Parallel wall trap detection (no unusable narrow gaps between facing walls)
  C. Cross-Floor Core Alignment & CAD Publishing Hygiene
     - Vertical alignment of elevators, wet cores (toilets/showers), and MEP shafts
     - Meter units ($INSUNITS=6), 0 DXF audit errors, 0 A-ANNO-MASK, 0 "下" stair labels, 0 stair hatches

Usage:
  python -B planlean_checker.py --spec default_arch_rules.planlean \\
      --levels F1=01_F1.dxf F2=02_F2.dxf F3=03_F3.dxf \\
      --out-dir ./planlean_report [--render-overlays]
"""

from __future__ import annotations

import argparse
import fnmatch
import json
import math
import re
import sys
from collections import defaultdict
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

import ezdxf
import networkx as nx
import numpy as np
from shapely.geometry import (
    GeometryCollection,
    LineString,
    MultiLineString,
    MultiPolygon,
    Point,
    Polygon,
    box,
)
from shapely.ops import linemerge, nearest_points, unary_union

try:
    from shapely import maximum_inscribed_circle
except ImportError:
    maximum_inscribed_circle = None


# ============================================================================
# 1. PlanLean DSL AST & Parser (.planlean)
# ============================================================================

@dataclass
class WaiverSpec:
    waiver_id: str
    category: str
    bbox: Tuple[float, float, float, float]
    level: str  # "*" for all levels
    reason: str = ""


@dataclass
class TheoremSpec:
    name: str
    severity: str  # "error" | "warning" | "info"
    doc: str
    formula: str
    tactic: str
    tactic_args: Dict[str, Any] = field(default_factory=dict)


@dataclass
class PlanLeanSpec:
    name: str = "UnnamedSpec"
    units: str = "meters"
    tolerance: float = 0.05
    params: Dict[str, Any] = field(default_factory=dict)
    bindings: Dict[str, List[str]] = field(default_factory=dict)
    waivers: List[WaiverSpec] = field(default_factory=list)
    theorems: List[TheoremSpec] = field(default_factory=list)


def _strip_comments(text: str) -> Tuple[str, Dict[int, str]]:
    """Strip `--` line comments and `/- ... -/` block comments while preserving doc comments `/-- ... -/`."""
    # Extract doc comments linked to following theorem
    out = []
    i = 0
    n = len(text)
    while i < n:
        if text[i : i + 3] == "/--":
            # Keep doc comments as a marker token
            end = text.find("-/", i + 3)
            if end == -1:
                break
            doc_body = text[i + 3 : end].strip()
            doc_clean = " ".join(line.strip() for line in doc_body.splitlines())
            out.append(f"\n__DOC__ {json.dumps(doc_clean, ensure_ascii=False)}\n")
            i = end + 2
        elif text[i : i + 2] == "/-":
            end = text.find("-/", i + 2)
            if end == -1:
                break
            i = end + 2
        elif text[i : i + 2] == "--":
            nl = text.find("\n", i)
            if nl == -1:
                break
            out.append("\n")
            i = nl + 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out), {}


def _parse_value(raw: str, params: Dict[str, Any]) -> Any:
    s = raw.strip()
    if s in params:
        return params[s]
    if s.lower() == "true":
        return True
    if s.lower() == "false":
        return False
    if (s.startswith('"') and s.endswith('"')) or (s.startswith("'") and s.endswith("'")):
        return s[1:-1]
    try:
        if "." in s or "e" in s.lower():
            return float(s)
        return int(s)
    except ValueError:
        return s


def parse_planlean(text: str) -> PlanLeanSpec:
    cleaned, _ = _strip_comments(text)
    spec = PlanLeanSpec()

    # Header: spec <Name> where
    m_spec = re.search(r"\bspec\s+([A-Za-z_][A-Za-z0-9_]*)\s+where\b", cleaned)
    if m_spec:
        spec.name = m_spec.group(1)

    m_units = re.search(r"\bunits\s*:=\s*([A-Za-z_]+)", cleaned)
    if m_units:
        spec.units = m_units.group(1)

    m_tol = re.search(r"\btolerance\s*:=\s*([0-9.eE+-]+)", cleaned)
    if m_tol:
        spec.tolerance = float(m_tol.group(1))

    # Params: param <name> : <Type> := <val>
    for m in re.finditer(
        r"\bparam\s+([A-Za-z_][A-Za-z0-9_]*)\s*:\s*([A-Za-z_]+)\s*:=\s*([^\n]+)",
        cleaned,
    ):
        pname, _ptype, pval = m.group(1), m.group(2), m.group(3).strip()
        spec.params[pname] = _parse_value(pval, spec.params)

    # Bindings: bind <Role> := layers ["a", "b"]
    for m in re.finditer(
        r"\bbind\s+([A-Za-z_][A-Za-z0-9_]*)\s*:=\s*(?:layers|text_layers)\s*\[([^\]]*)\]",
        cleaned,
        re.DOTALL,
    ):
        role = m.group(1)
        items = re.findall(r'"([^"]+)"|\'([^\']+)\'', m.group(2))
        spec.bindings[role] = [a or b for a, b in items]

    # Waivers: waiver <id> : <Category> at (x0, y0, x1, y1) on <level> reason "..."
    for m in re.finditer(
        r'\bwaiver\s+([A-Za-z0-9_-]+)\s*:\s*([A-Za-z_][A-Za-z0-9_]*)\s+at\s*\(\s*([0-9.eE+-]+)\s*,\s*([0-9.eE+-]+)\s*,\s*([0-9.eE+-]+)\s*,\s*([0-9.eE+-]+)\s*\)\s+on\s+([^\s]+)(?:\s+reason\s+"([^"]*)")?',
        cleaned,
    ):
        spec.waivers.append(
            WaiverSpec(
                waiver_id=m.group(1),
                category=m.group(2),
                bbox=(float(m.group(3)), float(m.group(4)), float(m.group(5)), float(m.group(6))),
                level=m.group(7),
                reason=m.group(8) or "",
            )
        )

    # Theorems: optional __DOC__ + theorem <name> [severity := ...] : <formula> by <tactic>(...)
    thm_pattern = re.compile(
        r'(?:__DOC__\s+(".*?")\s*)?\btheorem\s+([A-Za-z_][A-Za-z0-9_]*)\s*(?:\[\s*severity\s*:=\s*(error|warning|info)\s*\])?\s*:(.*?)\bby\s+([A-Za-z_][A-Za-z0-9_]*)(?:\s*\((.*?)\))?(?=\s*(?:__DOC__|\btheorem\b|\bwaiver\b|\bbind\b|\bparam\b|\Z))',
        re.DOTALL,
    )
    for m in thm_pattern.finditer(cleaned):
        doc_raw = m.group(1)
        doc = json.loads(doc_raw) if doc_raw else ""
        tname = m.group(2)
        sev = m.group(3) or "error"
        formula = " ".join(m.group(4).strip().split())
        tactic = m.group(5)
        args_str = m.group(6) or ""
        t_args: Dict[str, Any] = {}
        if args_str.strip():
            for kv in args_str.split(","):
                if ":=" in kv:
                    k, v = kv.split(":=", 1)
                    t_args[k.strip()] = _parse_value(v, spec.params)
        spec.theorems.append(
            TheoremSpec(
                name=tname,
                severity=sev,
                doc=doc,
                formula=formula,
                tactic=tactic,
                tactic_args=t_args,
            )
        )

    return spec


# ============================================================================
# 2. Typed Architectural Domain Model (Lifted from DXF)
# ============================================================================

@dataclass
class Counterexample:
    theorem: str
    code: str
    severity: str  # "error" | "warning" | "info"
    level: str
    location: Tuple[float, float]
    message: str
    hint: str = ""
    details: Dict[str, Any] = field(default_factory=dict)

    def to_dict(self) -> Dict[str, Any]:
        return {
            "theorem": self.theorem,
            "code": self.code,
            "severity": self.severity,
            "level": self.level,
            "location": [round(self.location[0], 3), round(self.location[1], 3)],
            "message": self.message,
            "hint": self.hint,
            "details": self.details,
        }


@dataclass
class TheoremResult:
    name: str
    tactic: str
    severity: str
    status: str  # "QED" | "COUNTEREXAMPLE" | "WAIVED" | "SKIPPED"
    formula: str
    witness: Dict[str, Any] = field(default_factory=dict)
    counterexamples: List[Counterexample] = field(default_factory=list)
    waived_count: int = 0

    def to_dict(self) -> Dict[str, Any]:
        return {
            "name": self.name,
            "tactic": self.tactic,
            "severity": self.severity,
            "status": self.status,
            "formula": self.formula,
            "witness": self.witness,
            "waived_count": self.waived_count,
            "counterexample_count": len(self.counterexamples),
            "counterexamples": [c.to_dict() for c in self.counterexamples],
        }


@dataclass
class DoorEntity:
    door_id: str
    level: str
    is_double: bool
    hinges: List[Tuple[float, float]]
    threshold: LineString
    swing_poly: Polygon
    clear_width: float
    normal: Tuple[float, float]
    midpoint: Tuple[float, float]
    layer: str
    space_a: Optional[str] = None
    space_b: Optional[str] = None
    role_a: Optional[str] = None
    role_b: Optional[str] = None


@dataclass
class SpaceCell:
    space_id: str
    level: str
    polygon: Polygon
    area: float
    inscribed_diam: float
    inscribed_center: Tuple[float, float]
    labels: List[str]
    role: str  # Exterior | Void | ElevatorShaft | StairLanding | MEPShaft | Corridor | Room | UnusableSliver
    door_ids: List[str] = field(default_factory=list)


@dataclass
class StairCluster:
    cluster_id: str
    level: str
    bbox_poly: Polygon
    centroid: Tuple[float, float]
    line_count: int
    break_count: int
    arrow_count: int
    up_labels: int
    down_labels: int


@dataclass
class TextAnchor:
    text: str
    pos: Tuple[float, float]
    layer: str


@dataclass
class LevelModel:
    level_id: str
    dxf_path: Path
    insunits: Optional[int]
    audit_errors: int
    layers: List[str]
    has_anno_mask: bool
    wall_polys: List[Tuple[Polygon, str]]
    wall_open_lines: List[Tuple[LineString, str]]
    wall_hatches: List[Tuple[Polygon, str]]
    glazing_polys: List[Tuple[Polygon, str]]
    column_polys: List[Tuple[Polygon, str]]
    elevator_polys: List[Tuple[Polygon, str]]
    railing_lines: List[Tuple[LineString, str]]
    void_geoms: List[Tuple[Any, str]]
    slab_edges: List[Tuple[Any, str]]
    stair_lines: List[Tuple[LineString, str]]
    stair_breaks: List[Tuple[LineString, str]]
    stair_arrows: List[Tuple[Any, str]]
    stair_hatches: int
    texts: List[TextAnchor]
    all_texts: List[TextAnchor]
    doors: List[DoorEntity]
    # Derived topological structures
    solid_envelope: Any = None
    wall_only_union: Any = None
    column_union: Any = None
    elevator_union: Any = None
    spaces: Dict[str, SpaceCell] = field(default_factory=dict)
    space_graph: Optional[nx.Graph] = None
    stair_clusters: List[StairCluster] = field(default_factory=list)
    building_envelope: Optional[Polygon] = None


# ============================================================================
# 3. DXF Geometry Utilities & Layer Matcher
# ============================================================================

def _layer_matches(layer: str, patterns: Sequence[str]) -> bool:
    lu = layer.upper()
    for pat in patterns:
        if fnmatch.fnmatch(lu, pat.upper()):
            return True
    return False


def _clean_mtext(raw: str) -> str:
    s = re.sub(r"\\[A-Za-z][^;]*;", "", raw)
    s = s.replace("\\P", " ").replace("{", "").replace("}", "")
    return " ".join(s.split()).strip()


def _lwpoly_to_coords(ent) -> Tuple[List[Tuple[float, float]], bool]:
    pts = [(float(p[0]), float(p[1])) for p in ent.get_points("xy")]
    if len(pts) < 2:
        return [], False
    closed = bool(ent.closed) or (len(pts) >= 3 and math.hypot(pts[0][0] - pts[-1][0], pts[0][1] - pts[-1][1]) < 1e-4)
    return pts, closed


def _poly_from_pts(pts: List[Tuple[float, float]]) -> Optional[Polygon]:
    if len(pts) < 3:
        return None
    try:
        p = Polygon(pts)
        if not p.is_valid:
            p = p.buffer(0)
        if p.is_empty:
            return None
        if isinstance(p, MultiPolygon):
            p = max(p.geoms, key=lambda g: g.area)
        if isinstance(p, Polygon) and p.area > 1e-5:
            return p
    except Exception:
        return None
    return None


def _iter_polygons(geom) -> List[Polygon]:
    if geom is None or geom.is_empty:
        return []
    if isinstance(geom, Polygon):
        return [geom] if geom.area > 1e-6 else []
    if isinstance(geom, (MultiPolygon, GeometryCollection)):
        out = []
        for g in geom.geoms:
            out.extend(_iter_polygons(g))
        return out
    return []


def _iter_lines(geom) -> List[LineString]:
    if geom is None or geom.is_empty:
        return []
    if isinstance(geom, LineString):
        return [geom] if geom.length > 1e-6 else []
    if isinstance(geom, (MultiLineString, GeometryCollection)):
        out = []
        for g in geom.geoms:
            out.extend(_iter_lines(g))
        return out
    return []


def _inscribed_circle(poly: Polygon) -> Tuple[float, Tuple[float, float]]:
    """Compute (diameter, (cx, cy)) of maximum inscribed circle inside poly."""
    if poly.is_empty or poly.area < 1e-5:
        c = poly.representative_point() if not poly.is_empty else Point(0, 0)
        return 0.0, (float(c.x), float(c.y))
    if maximum_inscribed_circle is not None:
        try:
            tol = max(0.02, min(0.15, math.sqrt(poly.area) * 0.01))
            seg = maximum_inscribed_circle(poly, tolerance=tol)
            if isinstance(seg, LineString) and len(seg.coords) >= 2:
                c0 = seg.coords[0]
                r = seg.length
                return float(2.0 * r), (float(c0[0]), float(c0[1]))
        except Exception:
            pass
    # Fallback: binary search on negative buffer
    lo, hi = 0.0, math.sqrt(poly.area)
    best_pt = poly.representative_point()
    for _ in range(12):
        mid = 0.5 * (lo + hi)
        er = poly.buffer(-mid)
        if not er.is_empty:
            lo = mid
            best_pt = er.representative_point()
        else:
            hi = mid
    return float(2.0 * lo), (float(best_pt.x), float(best_pt.y))


def _arc_points(cx: float, cy: float, r: float, a0_deg: float, a1_deg: float, n: int = 16) -> List[Tuple[float, float]]:
    a0 = a0_deg % 360.0
    a1 = a1_deg % 360.0
    sweep = (a1 - a0) % 360.0
    if sweep < 1e-3:
        sweep = 360.0
    pts = []
    for k in range(n + 1):
        ang = math.radians(a0 + sweep * k / n)
        pts.append((cx + r * math.cos(ang), cy + r * math.sin(ang)))
    return pts


def _extract_doors(
    level_id: str,
    door_arcs: List[Tuple[Tuple[float, float], float, float, float, str]],
    door_leaves: List[Tuple[Tuple[float, float], Tuple[float, float], str]],
) -> List[DoorEntity]:
    """Reconstruct exact Door portals (hinge, threshold line, swing sector) and pair double doors."""
    singles = []
    for idx, (center, r, a0, a1, layer) in enumerate(door_arcs):
        if r < 0.25 or r > 3.5:
            continue
        cx, cy = center
        p_start = (cx + r * math.cos(math.radians(a0)), cy + r * math.sin(math.radians(a0)))
        p_end = (cx + r * math.cos(math.radians(a1)), cy + r * math.sin(math.radians(a1)))

        # Match against leaf segments to identify which ray is the open leaf vs closed threshold!
        best_open = None
        best_err = 1e9
        for q0, q1, _ in door_leaves:
            # Check if one end matches hinge center
            d_c0 = math.hypot(q0[0] - cx, q0[1] - cy)
            d_c1 = math.hypot(q1[0] - cx, q1[1] - cy)
            if min(d_c0, d_c1) > max(0.18, r * 0.22):
                continue
            tip = q1 if d_c0 <= d_c1 else q0
            err_s = math.hypot(tip[0] - p_start[0], tip[1] - p_start[1])
            err_e = math.hypot(tip[0] - p_end[0], tip[1] - p_end[1])
            if err_s < best_err:
                best_err = err_s
                best_open = "start"
            if err_e < best_err:
                best_err = err_e
                best_open = "end"

        if best_open == "start":
            open_pt, latch_pt = p_start, p_end
        elif best_open == "end":
            open_pt, latch_pt = p_end, p_start
        else:
            # Default heuristic: p_start = latch, p_end = open
            latch_pt, open_pt = p_start, p_end

        arc_pts = _arc_points(cx, cy, r, a0, a1, n=12)
        sector_pts = [center] + arc_pts + [center]
        swing_poly = _poly_from_pts(sector_pts) or Point(cx, cy).buffer(r * 0.5)
        thresh = LineString([center, latch_pt])
        singles.append(
            {
                "idx": idx,
                "hinge": center,
                "latch": latch_pt,
                "open": open_pt,
                "radius": r,
                "threshold": thresh,
                "swing": swing_poly,
                "layer": layer,
                "paired": False,
            }
        )

    # Pair double doors whose latch endpoints meet within 0.30 m and thresholds are nearly collinear
    doors: List[DoorEntity] = []
    d_counter = 0
    for i in range(len(singles)):
        if singles[i]["paired"]:
            continue
        si = singles[i]
        partner = None
        best_d = 0.32
        vi = np.array([si["latch"][0] - si["hinge"][0], si["latch"][1] - si["hinge"][1]])
        li = np.linalg.norm(vi)
        if li > 1e-6:
            vi /= li
        for j in range(i + 1, len(singles)):
            if singles[j]["paired"]:
                continue
            sj = singles[j]
            dlatch = math.hypot(si["latch"][0] - sj["latch"][0], si["latch"][1] - sj["latch"][1])
            if dlatch < best_d:
                vj = np.array([sj["latch"][0] - sj["hinge"][0], sj["latch"][1] - sj["hinge"][1]])
                lj = np.linalg.norm(vj)
                if lj > 1e-6:
                    vj /= lj
                    # Opposing collinear latches: dot(vi, vj) < -0.85
                    if float(np.dot(vi, vj)) < -0.85:
                        best_d = dlatch
                        partner = j

        d_counter += 1
        if partner is not None:
            sj = singles[partner]
            si["paired"] = True
            sj["paired"] = True
            h1, h2 = si["hinge"], sj["hinge"]
            thresh = LineString([h1, h2])
            swing_u = unary_union([si["swing"], sj["swing"]])
            if not isinstance(swing_u, Polygon):
                swing_u = swing_u.convex_hull
            dx, dy = h2[0] - h1[0], h2[1] - h1[1]
            L = math.hypot(dx, dy)
            nx_v, ny_v = (-dy / L, dx / L) if L > 1e-6 else (0.0, 1.0)
            mid = (0.5 * (h1[0] + h2[0]), 0.5 * (h1[1] + h2[1]))
            doors.append(
                DoorEntity(
                    door_id=f"{level_id}:D{d_counter:03d}",
                    level=level_id,
                    is_double=True,
                    hinges=[h1, h2],
                    threshold=thresh,
                    swing_poly=swing_u,
                    clear_width=L,
                    normal=(nx_v, ny_v),
                    midpoint=mid,
                    layer=si["layer"],
                )
            )
        else:
            si["paired"] = True
            h1, lp = si["hinge"], si["latch"]
            dx, dy = lp[0] - h1[0], lp[1] - h1[1]
            L = math.hypot(dx, dy)
            nx_v, ny_v = (-dy / L, dx / L) if L > 1e-6 else (0.0, 1.0)
            mid = (0.5 * (h1[0] + lp[0]), 0.5 * (h1[1] + lp[1]))
            doors.append(
                DoorEntity(
                    door_id=f"{level_id}:D{d_counter:03d}",
                    level=level_id,
                    is_double=False,
                    hinges=[h1],
                    threshold=si["threshold"],
                    swing_poly=si["swing"],
                    clear_width=L,
                    normal=(nx_v, ny_v),
                    midpoint=mid,
                    layer=si["layer"],
                )
            )
    return doors


# ============================================================================
# 4. DXF Topological Lifter (DXF -> LevelModel)
# ============================================================================

def lift_dxf_level(level_id: str, dxf_path: Path, spec: PlanLeanSpec) -> LevelModel:
    doc = ezdxf.readfile(str(dxf_path))
    aud = doc.audit()
    msp = doc.modelspace()
    insunits = doc.header.get("$INSUNITS", None)
    layers = sorted(l.dxf.name for l in doc.layers)
    has_anno_mask = any("MASK" in l.upper() for l in layers)

    b = spec.bindings
    wall_pats = b.get("Wall", ["A-WALL*", "A-PART-WALL", "A-CUT-WALL", "A-*-CUT-STRUCT"])
    hatch_pats = b.get("WallHatch", ["A-WALL-FILL", "A-PART-FILL", "A-CUT-FILL", "A-*-CUT-FILL"])
    glaz_pats = b.get("Glazing", ["A-WIND-DBL", "A-GLAZ-DOUBLE", "A-*-CUT-GLASS"])
    col_pats = b.get("Column", ["A-COL-CUT", "A-COL-FILL"])
    door_pats = b.get("Door", ["A-DOOR*", "A-*-VIS-DOOR"])
    stair_pats = b.get("Stair", ["A-STAIR", "A-STAIR-OUTLINE", "A-STAIR-VIS", "A-*-VIS-STAIR"])
    sbreak_pats = b.get("StairBreak", ["A-STAIR-BREAK", "A-*-STAIR-BREAK"])
    sarrow_pats = b.get("StairArrow", ["A-STAIR-ARROW", "A-*-STAIR-ARROW", "A-*-STAIR-TEXT"])
    elev_pats = b.get("Elevator", ["A-ELEV*"])
    rail_pats = b.get("Railing", ["A-RAIL*", "A-ROOF-RAIL"])
    void_pats = b.get("Void", ["A-VOID*", "A-*-VOID-SYM"])
    slab_pats = b.get("SlabEdge", ["A-SLAB-EDGE", "A-VIS-ARCH"])
    label_pats = b.get("RoomLabel", ["A-ANNO-TEXT", "A-ANNO-ROOM", "A-ANNO-SUB", "A-TEXT*"])
    ignore_pats = b.get("Ignore", [])

    wall_polys: List[Tuple[Polygon, str]] = []
    wall_open_lines: List[Tuple[LineString, str]] = []
    wall_hatches: List[Tuple[Polygon, str]] = []
    glazing_polys: List[Tuple[Polygon, str]] = []
    column_polys: List[Tuple[Polygon, str]] = []
    elevator_polys: List[Tuple[Polygon, str]] = []
    railing_lines: List[Tuple[LineString, str]] = []
    void_geoms: List[Tuple[Any, str]] = []
    slab_edges: List[Tuple[Any, str]] = []
    stair_lines: List[Tuple[LineString, str]] = []
    stair_breaks: List[Tuple[LineString, str]] = []
    stair_arrows: List[Tuple[Any, str]] = []
    stair_hatches = 0
    texts: List[TextAnchor] = []
    all_texts: List[TextAnchor] = []
    door_arcs = []
    door_leaves = []

    for ent in msp:
        layer = ent.dxf.layer
        etype = ent.dxftype()

        # Always collect texts (even on stair/label layers)
        if etype in ("TEXT", "MTEXT"):
            if etype == "TEXT":
                txt = ent.dxf.text.strip()
                pt = ent.get_placement()[1]
                pos = (float(pt.x), float(pt.y))
            else:
                txt = _clean_mtext(ent.text)
                pt = ent.dxf.insert
                pos = (float(pt.x), float(pt.y))
            if txt:
                ta = TextAnchor(text=txt, pos=pos, layer=layer)
                all_texts.append(ta)
                if _layer_matches(layer, label_pats) or _layer_matches(layer, sarrow_pats):
                    texts.append(ta)
            continue

        # Count stair hatches before ignore
        if etype == "HATCH" and "STAIR" in layer.upper() and "ARROW" not in layer.upper():
            stair_hatches += 1

        if _layer_matches(layer, ignore_pats):
            continue

        # --- Doors ---
        if _layer_matches(layer, door_pats):
            if etype == "ARC":
                c = ent.dxf.center
                door_arcs.append(((float(c.x), float(c.y)), float(ent.dxf.radius), float(ent.dxf.start_angle), float(ent.dxf.end_angle), layer))
            elif etype == "LINE":
                s, e = ent.dxf.start, ent.dxf.end
                door_leaves.append(((float(s.x), float(s.y)), (float(e.x), float(e.y)), layer))
            elif etype == "LWPOLYLINE":
                pts, _ = _lwpoly_to_coords(ent)
                if len(pts) == 2:
                    door_leaves.append((pts[0], pts[1], layer))
                elif len(pts) > 2:
                    for k in range(len(pts) - 1):
                        door_leaves.append((pts[k], pts[k + 1], layer))
            continue

        # --- Wall Hatches ---
        if etype == "HATCH" and _layer_matches(layer, hatch_pats):
            for pth in ent.paths:
                if hasattr(pth, "vertices") and len(pth.vertices) >= 3:
                    p = _poly_from_pts([(float(v[0]), float(v[1])) for v in pth.vertices])
                    if p is not None:
                        wall_hatches.append((p, layer))
            continue

        # --- Walls ---
        if _layer_matches(layer, wall_pats):
            if etype == "LWPOLYLINE":
                pts, closed = _lwpoly_to_coords(ent)
                if closed:
                    p = _poly_from_pts(pts)
                    if p is not None:
                        wall_polys.append((p, layer))
                elif len(pts) >= 2:
                    wall_open_lines.append((LineString(pts), layer))
            elif etype == "LINE":
                s, e = ent.dxf.start, ent.dxf.end
                ls = LineString([(float(s.x), float(s.y)), (float(e.x), float(e.y))])
                if ls.length > 1e-4:
                    wall_open_lines.append((ls, layer))
            continue

        # --- Glazing / Curtain Walls ---
        if _layer_matches(layer, glaz_pats):
            if etype == "LWPOLYLINE":
                pts, closed = _lwpoly_to_coords(ent)
                if closed:
                    p = _poly_from_pts(pts)
                    if p is not None:
                        glazing_polys.append((p, layer))
                elif len(pts) >= 2:
                    ls = LineString(pts)
                    if ls.length > 0.05:
                        glazing_polys.append((ls.buffer(0.08, cap_style=2), layer))
            continue

        # --- Columns ---
        if _layer_matches(layer, col_pats):
            if etype == "LWPOLYLINE":
                pts, closed = _lwpoly_to_coords(ent)
                if closed:
                    p = _poly_from_pts(pts)
                    if p is not None:
                        column_polys.append((p, layer))
            elif etype == "CIRCLE":
                c = ent.dxf.center
                column_polys.append((Point(float(c.x), float(c.y)).buffer(float(ent.dxf.radius)), layer))
            continue

        # --- Elevators ---
        if _layer_matches(layer, elev_pats):
            if etype == "LWPOLYLINE":
                pts, closed = _lwpoly_to_coords(ent)
                if closed:
                    p = _poly_from_pts(pts)
                    if p is not None and p.area > 0.5:
                        elevator_polys.append((p, layer))
            continue

        # --- Stairs ---
        if _layer_matches(layer, sbreak_pats):
            if etype == "LWPOLYLINE":
                pts, _ = _lwpoly_to_coords(ent)
                if len(pts) >= 2:
                    stair_breaks.append((LineString(pts), layer))
            elif etype == "LINE":
                s, e = ent.dxf.start, ent.dxf.end
                stair_breaks.append((LineString([(float(s.x), float(s.y)), (float(e.x), float(e.y))]), layer))
            continue

        if _layer_matches(layer, sarrow_pats):
            if etype == "LWPOLYLINE":
                pts, _ = _lwpoly_to_coords(ent)
                if len(pts) >= 2:
                    stair_arrows.append((LineString(pts), layer))
            elif etype == "LINE":
                s, e = ent.dxf.start, ent.dxf.end
                stair_arrows.append((LineString([(float(s.x), float(s.y)), (float(e.x), float(e.y))]), layer))
            continue

        if _layer_matches(layer, stair_pats):
            if etype == "LWPOLYLINE":
                pts, closed = _lwpoly_to_coords(ent)
                if len(pts) >= 2:
                    if closed:
                        pts = pts + [pts[0]]
                    stair_lines.append((LineString(pts), layer))
            elif etype == "LINE":
                s, e = ent.dxf.start, ent.dxf.end
                stair_lines.append((LineString([(float(s.x), float(s.y)), (float(e.x), float(e.y))]), layer))
            continue

        # --- Railings ---
        if _layer_matches(layer, rail_pats):
            if etype == "LWPOLYLINE":
                pts, closed = _lwpoly_to_coords(ent)
                if len(pts) >= 2:
                    if closed:
                        pts = pts + [pts[0]]
                    railing_lines.append((LineString(pts), layer))
            elif etype == "LINE":
                s, e = ent.dxf.start, ent.dxf.end
                railing_lines.append((LineString([(float(s.x), float(s.y)), (float(e.x), float(e.y))]), layer))
            continue

        # --- Voids ---
        if _layer_matches(layer, void_pats):
            if etype == "LWPOLYLINE":
                pts, _ = _lwpoly_to_coords(ent)
                if len(pts) >= 2:
                    void_geoms.append((LineString(pts), layer))
            elif etype == "LINE":
                s, e = ent.dxf.start, ent.dxf.end
                void_geoms.append((LineString([(float(s.x), float(s.y)), (float(e.x), float(e.y))]), layer))
            continue

        # --- Slab Edges ---
        if _layer_matches(layer, slab_pats):
            if etype == "LWPOLYLINE":
                pts, closed = _lwpoly_to_coords(ent)
                if closed:
                    p = _poly_from_pts(pts)
                    if p is not None:
                        slab_edges.append((p, layer))
                elif len(pts) >= 2:
                    slab_edges.append((LineString(pts), layer))
            continue

    # If wall_polys is empty but wall_hatches exist, fallback to wall_hatches
    if not wall_polys and wall_hatches:
        wall_polys = list(wall_hatches)

    # Also detect elevator boxes from "客梯"/"货梯"/"电梯" text if A-ELEV had no closed polygons
    doors = _extract_doors(level_id, door_arcs, door_leaves)

    model = LevelModel(
        level_id=level_id,
        dxf_path=dxf_path,
        insunits=insunits,
        audit_errors=len(aud.errors),
        layers=layers,
        has_anno_mask=has_anno_mask,
        wall_polys=wall_polys,
        wall_open_lines=wall_open_lines,
        wall_hatches=wall_hatches,
        glazing_polys=glazing_polys,
        column_polys=column_polys,
        elevator_polys=elevator_polys,
        railing_lines=railing_lines,
        void_geoms=void_geoms,
        slab_edges=slab_edges,
        stair_lines=stair_lines,
        stair_breaks=stair_breaks,
        stair_arrows=stair_arrows,
        stair_hatches=stair_hatches,
        texts=texts,
        all_texts=all_texts,
        doors=doors,
    )
    _build_level_topology(model, spec)
    return model


def _cluster_stairs_on_level(model: LevelModel) -> List[StairCluster]:
    """Group nearby stair lines, breaks, arrows and labels into discrete StairCluster objects."""
    if not model.stair_lines:
        return []
    # Buffer stair lines by 1.2 m and union to find connected stair flight clusters
    buffered = [ls.buffer(1.2) for ls, _ in model.stair_lines if ls.length > 0.05]
    if not buffered:
        return []
    merged = unary_union(buffered)
    polys = _iter_polygons(merged)
    clusters: List[StairCluster] = []
    for idx, poly in enumerate(polys, 1):
        tight_lines = [ls for ls, _ in model.stair_lines if poly.intersects(ls)]
        if len(tight_lines) < 3:
            continue
        tight_box = unary_union(tight_lines).envelope
        if not isinstance(tight_box, Polygon) or tight_box.area < 2.0:
            continue
        search_area = tight_box.buffer(1.8)
        brk_cnt = sum(1 for brk, _ in model.stair_breaks if search_area.intersects(brk))
        arr_cnt = sum(1 for arr, _ in model.stair_arrows if search_area.intersects(arr))
        up_cnt = 0
        down_cnt = 0
        for ta in model.all_texts:
            if search_area.contains(Point(ta.pos)):
                t = ta.text.strip()
                if t == "上" or t.startswith("上"):
                    up_cnt += 1
                elif t == "下" or t.startswith("下"):
                    down_cnt += 1
        c = tight_box.centroid
        clusters.append(
            StairCluster(
                cluster_id=f"{model.level_id}:ST{idx:02d}",
                level=model.level_id,
                bbox_poly=tight_box,
                centroid=(float(c.x), float(c.y)),
                line_count=len(tight_lines),
                break_count=brk_cnt,
                arrow_count=arr_cnt,
                up_labels=up_cnt,
                down_labels=down_cnt,
            )
        )
    return clusters


def _build_level_topology(model: LevelModel, spec: PlanLeanSpec) -> None:
    """Build SolidEnvelope, SpaceCell partition, Portal-Space bindings, and Circulation Graph."""
    # Heal microscopic floating-point gaps (~2mm) when forming unified structural/wall envelope
    w_geoms = [p for p, _ in model.wall_polys]
    if model.wall_open_lines:
        w_geoms.extend([ls.buffer(0.10, cap_style=2) for ls, _ in model.wall_open_lines if ls.length > 0.05])
    # Glazing frames are often drawn as hollow double-line rectangles; fill their exterior ring as solid barrier
    g_geoms = []
    for p, _ in model.glazing_polys:
        try:
            g_geoms.append(Polygon(p.exterior.coords).buffer(0))
        except Exception:
            g_geoms.append(p)
    c_geoms = [p for p, _ in model.column_polys]
    e_geoms = [p for p, _ in model.elevator_polys]

    # Use mitre join_style=2 so 90-degree wall corners stay razor-sharp (NEVER rounded!)
    model.wall_only_union = (
        unary_union(w_geoms).buffer(0.002, join_style=2, mitre_limit=2.0).buffer(-0.002, join_style=2, mitre_limit=2.0)
        if w_geoms
        else Polygon()
    )
    model.column_union = unary_union(c_geoms) if c_geoms else Polygon()
    model.elevator_union = unary_union(e_geoms) if e_geoms else Polygon()

    all_solid = w_geoms + g_geoms + c_geoms
    if all_solid:
        model.solid_envelope = (
            unary_union(all_solid)
            .buffer(0.003, join_style=2, mitre_limit=2.0)
            .buffer(-0.003, join_style=2, mitre_limit=2.0)
        )
    else:
        model.solid_envelope = Polygon()

    model.stair_clusters = _cluster_stairs_on_level(model)

    if model.solid_envelope.is_empty:
        return

    minx, miny, maxx, maxy = model.solid_envelope.bounds
    domain = box(minx - 15.0, miny - 15.0, maxx + 15.0, maxy + 15.0)
    # Build interior floorplate footprint from SlabEdge polygons if available, else morphological closing of walls+glazing
    slab_polys = [g for g, _ in model.slab_edges if isinstance(g, Polygon) and g.area > 40.0]
    if slab_polys:
        model.building_envelope = unary_union(slab_polys).buffer(0.35, join_style=2)
    else:
        # Approximate building footprint by closing openings up to ~8m on solid_envelope
        closed_fp = model.solid_envelope.buffer(4.5, join_style=2).buffer(-4.5, join_style=2)
        filled = [Polygon(p.exterior.coords) for p in _iter_polygons(closed_fp) if p.area > 30.0]
        model.building_envelope = unary_union(filled) if filled else model.solid_envelope.convex_hull

    # Build virtual barriers to separate Rooms from Corridors across doorways
    barriers = [model.solid_envelope]
    # Add outer slab perimeter boundary as thin virtual separator so open foyer entrances don't flood-fill Exterior into interior Corridors!
    if slab_polys:
        for sp in slab_polys:
            barriers.append(sp.boundary.buffer(0.04, cap_style=2))
    for d in model.doors:
        # Extend threshold slightly by 0.14 m at ends so it seals tightly to wall jambs
        coords = list(d.threshold.coords)
        p0, p1 = np.array(coords[0]), np.array(coords[-1])
        vec = p1 - p0
        L = np.linalg.norm(vec)
        if L > 1e-4:
            u = vec / L
            ext_line = LineString([tuple(p0 - u * 0.16), tuple(p1 + u * 0.16)])
            barriers.append(ext_line.buffer(0.06, cap_style=2))
    if not model.elevator_union.is_empty:
        barriers.append(model.elevator_union)

    closed_barriers = unary_union(barriers)
    free_geom = domain.difference(closed_barriers)
    free_polys = _iter_polygons(free_geom)

    min_room_area = float(spec.params.get("min_room_area", 1.50))
    min_room_diam = float(spec.params.get("min_room_inscribed_diam", 0.80))

    # Classify each topological space cell
    ext_boundary = domain.boundary
    void_union = unary_union([g for g, _ in model.void_geoms]) if model.void_geoms else Polygon()

    CORRIDOR_KW = ("过道", "走廊", "环廊", "门厅", "前厅", "大厅", "连廊", "连桥", "光廊", "步道", "广场", "入口", "通道", "集散", "观摩廊", "环道", "屋顶花园", "平台")
    VOID_KW = ("上空", "挑空")
    MEP_KW = ("风道", "管井", "烟道", "电井", "水井", "弱电井", "强电井", "竖井", "井道")
    STAIR_KW = ("楼梯", "ST0", "ST1", "ST2", "ST3", "ST4", "ST5")
    ELEV_KW = ("客梯", "货梯", "电梯", "无障碍梯")
    ARENA_KW = ("比赛内场", "篮球场", "训练场", "看台", "主席台", "活动席")

    raw_cells: List[SpaceCell] = []
    for idx, poly in enumerate(free_polys, 1):
        if poly.area < 0.05:
            continue
        is_ext = poly.boundary.intersects(ext_boundary)
        labels = []
        if not is_ext:
            for ta in model.texts:
                if poly.contains(Point(ta.pos)):
                    labels.append(ta.text)
        diam, icenter = _inscribed_circle(poly) if not is_ext else (99.0, (minx - 5.0, miny - 5.0))
        # Ignore micro-drafting cavities (< 0.08 m inscribed diam, e.g. double-line window/slab edge seam)
        if not is_ext and diam < 0.08:
            continue
        sid = f"{model.level_id}:S{idx:03d}"

        label_blob = " ".join(labels)
        if is_ext:
            role = "Exterior"
        elif any(k in label_blob for k in VOID_KW) or (not void_union.is_empty and poly.intersects(void_union) and poly.area > 40.0):
            role = "Void"
        elif any(k in label_blob for k in ELEV_KW) and poly.area < 25.0:
            role = "ElevatorShaft"
        elif any(k in label_blob for k in MEP_KW) and poly.area < 12.0:
            role = "MEPShaft"
        elif poly.area < min_room_area or diam < min_room_diam:
            role = "UnusableSliver"
        elif any(k in label_blob for k in CORRIDOR_KW) or any(k in label_blob for k in ARENA_KW):
            role = "Corridor"
        elif any(k in label_blob for k in STAIR_KW) and poly.area < 45.0:
            role = "StairLanding"
        else:
            role = "Room"

        raw_cells.append(
            SpaceCell(
                space_id=sid,
                level=model.level_id,
                polygon=poly,
                area=float(poly.area),
                inscribed_diam=float(diam),
                inscribed_center=icenter,
                labels=labels,
                role=role,
            )
        )

    # Also register explicit elevator shaft polygons as ElevatorShaft cells
    for eidx, (epoly, _) in enumerate(model.elevator_polys, 1):
        diam, ic = _inscribed_circle(epoly)
        esid = f"{model.level_id}:ELEV{eidx:02d}"
        raw_cells.append(
            SpaceCell(
                space_id=esid,
                level=model.level_id,
                polygon=epoly,
                area=float(epoly.area),
                inscribed_diam=float(diam),
                inscribed_center=ic,
                labels=["电梯井"],
                role="ElevatorShaft",
            )
        )

    model.spaces = {sc.space_id: sc for sc in raw_cells}

    # Bind each Door to the two spaces (space_a, space_b) on either side of its threshold
    def find_space_at(pt: Point, fallback_dir: Tuple[float, float]) -> Optional[SpaceCell]:
        # Try offset distances 0.45, 0.70, 0.95 m in case wall is thick
        for dist in (0.45, 0.75, 1.05):
            q = Point(pt.x + fallback_dir[0] * dist, pt.y + fallback_dir[1] * dist)
            for sc in model.spaces.values():
                if sc.polygon.contains(q):
                    return sc
        return None

    for d in model.doors:
        mp = Point(d.midpoint)
        nx_v, ny_v = d.normal
        sa = find_space_at(mp, (nx_v, ny_v))
        sb = find_space_at(mp, (-nx_v, -ny_v))
        if sa is not None:
            d.space_a = sa.space_id
            d.role_a = sa.role
            sa.door_ids.append(d.door_id)
        if sb is not None:
            d.space_b = sb.space_id
            d.role_b = sb.role
            if sb.space_id != (sa.space_id if sa else None):
                sb.door_ids.append(d.door_id)

    # Promote unlabeled/large multi-door interior halls (door_degree >= 3 and area >= 35 m^2) to Corridor!
    # Also mark cells overlapping a StairCluster as StairLanding if small (<45 m^2)
    for sc in model.spaces.values():
        if sc.role == "Room":
            if len(sc.door_ids) >= 3 and sc.area >= 35.0:
                sc.role = "Corridor"
            elif sc.area >= 180.0 and not sc.labels:
                sc.role = "Corridor"
            elif sc.area < 45.0 and any(st.bbox_poly.buffer(0.6).intersects(sc.polygon) for st in model.stair_clusters):
                if not sc.labels:
                    sc.role = "StairLanding"

    # Refresh door cached roles after Corridor/StairLanding promotion
    for d in model.doors:
        if d.space_a and d.space_a in model.spaces:
            d.role_a = model.spaces[d.space_a].role
        if d.space_b and d.space_b in model.spaces:
            d.role_b = model.spaces[d.space_b].role

    # Build single-floor Space-Portal Circulation Graph
    G = nx.Graph()
    for sc in model.spaces.values():
        if sc.role not in ("Void", "ElevatorShaft", "MEPShaft", "UnusableSliver"):
            G.add_node(sc.space_id, role=sc.role, labels=sc.labels, area=sc.area)
    for d in model.doors:
        if d.space_a and d.space_b and d.space_a != d.space_b:
            if d.space_a in G and d.space_b in G:
                G.add_edge(d.space_a, d.space_b, via="door", door_id=d.door_id, width=d.clear_width)
    model.space_graph = G


# ============================================================================
# 5. Waiver Helper
# ============================================================================

def _is_waived(spec: PlanLeanSpec, level_id: str, pt: Tuple[float, float], category: Optional[str] = None) -> bool:
    x, y = pt
    for w in spec.waivers:
        if w.level != "*" and w.level != level_id:
            continue
        if category and w.category != category and w.category != "*":
            continue
        x0, y0, x1, y1 = w.bbox
        if min(x0, x1) <= x <= max(x0, x1) and min(y0, y1) <= y <= max(y0, y1):
            return True
    return False


# ============================================================================
# 6. Formal Proof Tactics (Lean-style Verification Procedures)
# ============================================================================

def _extract_wall_end_caps(poly: Polygon, min_thick: float = 0.06, max_thick: float = 0.85) -> List[Dict[str, Any]]:
    """
    Detect true terminal wall end-caps on ANY closed polygon ring (exterior or interior).
    An end-cap is a short edge (thickness in [min_thick, max_thick]) flanked by two
    roughly parallel edges pointing back into the wall body (angle diff < 25 deg),
    with near-90-deg turns at both corners.
    """
    caps = []
    rings = [poly.exterior] + list(poly.interiors)
    for ring in rings:
        coords = list(ring.coords)
        if len(coords) < 4:
            continue
        # Remove duplicate closing vertex
        pts = [np.array(c[:2], dtype=float) for c in coords[:-1]]
        n = len(pts)
        if n < 4:
            continue
        for i in range(n):
            p_prev = pts[(i - 1) % n]
            p0 = pts[i]
            p1 = pts[(i + 1) % n]
            p_next = pts[(i + 2) % n]

            e_cap = p1 - p0
            L_cap = float(np.linalg.norm(e_cap))
            if not (min_thick <= L_cap <= max_thick):
                continue

            v_a = p_prev - p0  # vector going back along side A from cap
            v_b = p_next - p1  # vector going back along side B from cap
            La = float(np.linalg.norm(v_a))
            Lb = float(np.linalg.norm(v_b))
            if La < 0.05 or Lb < 0.05:
                continue

            ua = v_a / La
            ub = v_b / Lb
            uc = e_cap / L_cap

            # Side edges must be roughly parallel and pointing same direction (into wall)
            if float(np.dot(ua, ub)) < 0.90:
                continue
            # Both side edges roughly perpendicular to cap edge (|dot| < 0.35, i.e., within ~20 deg of 90)
            if abs(float(np.dot(ua, uc))) > 0.35 or abs(float(np.dot(ub, uc))) > 0.35:
                continue

            # Outward direction pointing OUT of the wall end-cap
            u_in = (ua + ub)
            u_in_norm = float(np.linalg.norm(u_in))
            if u_in_norm < 1e-6:
                continue
            u_in /= u_in_norm
            u_out = -u_in
            mid = 0.5 * (p0 + p1)

            # Verify mid + tiny step along u_out is OUTSIDE poly (true convex end-cap, not inner U-slot!)
            test_out = Point(float(mid[0] + u_out[0] * 0.03), float(mid[1] + u_out[1] * 0.03))
            test_in = Point(float(mid[0] + u_in[0] * 0.03), float(mid[1] + u_in[1] * 0.03))
            if poly.contains(test_out) or not poly.contains(test_in):
                continue

            caps.append(
                {
                    "mid": (float(mid[0]), float(mid[1])),
                    "p0": (float(p0[0]), float(p0[1])),
                    "p1": (float(p1[0]), float(p1[1])),
                    "thickness": L_cap,
                    "u_out": (float(u_out[0]), float(u_out[1])),
                    "stub_len": min(La, Lb),
                    "side_lens": (La, Lb),
                }
            )
    return caps


def tactic_prove_wall_no_isolated(
    levels: Dict[str, LevelModel], spec: PlanLeanSpec, thm: TheoremSpec
) -> TheoremResult:
    snap_tol = float(thm.tactic_args.get("snap_tol", spec.params.get("wall_snap_tol", 0.12)))
    min_len = float(thm.tactic_args.get("min_len", spec.params.get("wall_min_isolated_len", 0.45)))
    ces: List[Counterexample] = []
    waived = 0
    total_components = 0

    for lid, lv in levels.items():
        if lv.solid_envelope is None or lv.solid_envelope.is_empty:
            continue
        # Cluster walls + glazing + columns within snap_tol
        merged = lv.solid_envelope.buffer(snap_tol * 0.5).buffer(-snap_tol * 0.5)
        comps = _iter_polygons(merged)
        total_components += len(comps)
        if len(comps) <= 1:
            continue
        largest_area = max(c.area for c in comps)

        # Group isolated candidates by quantized (length, width) to detect rhythmic structural fin/pier arrays (>= 3 identical members)
        candidates = []
        for comp in comps:
            if comp.area >= max(18.0, largest_area * 0.15):
                continue
            if not lv.column_union.is_empty:
                col_ratio = comp.intersection(lv.column_union.buffer(0.05)).area / max(comp.area, 1e-6)
                if col_ratio > 0.65:
                    continue
            if not lv.wall_only_union.is_empty:
                wall_ratio = comp.intersection(lv.wall_only_union.buffer(0.05)).area / max(comp.area, 1e-6)
                if wall_ratio < 0.25:
                    continue

            mrr = comp.minimum_rotated_rectangle
            mrr_coords = list(mrr.exterior.coords)
            if len(mrr_coords) < 5:
                continue
            d1 = math.hypot(mrr_coords[1][0] - mrr_coords[0][0], mrr_coords[1][1] - mrr_coords[0][1])
            d2 = math.hypot(mrr_coords[2][0] - mrr_coords[1][0], mrr_coords[2][1] - mrr_coords[1][1])
            length, width = max(d1, d2), min(d1, d2)
            aspect = length / max(width, 1e-4)

            if length < min_len or aspect < 2.2:
                continue
            if any(d.threshold.distance(comp) < 0.35 for d in lv.doors):
                continue

            c = comp.centroid
            pt = (float(c.x), float(c.y))
            if _is_waived(spec, lid, pt, "SpecialConstruct"):
                waived += 1
                continue
            key = (round(length, 1), round(width, 1))
            candidates.append((key, length, width, comp.area, pt))

        by_dim: Dict[Tuple[float, float], List[Any]] = defaultdict(list)
        for item in candidates:
            by_dim[item[0]].append(item)

        for key, items in by_dim.items():
            if len(items) >= 3:
                # Rhythmic repeated structural fin / feature-wall / buttress array -> advisory INFO instead of N errors!
                avg_x = sum(it[4][0] for it in items) / len(items)
                avg_y = sum(it[4][1] for it in items) / len(items)
                ces.append(
                    Counterexample(
                        theorem=thm.name,
                        code="REPEATED_STRUCTURAL_FIN_ARRAY",
                        severity="info",
                        level=lid,
                        location=(avg_x, avg_y),
                        message=f"检测到 {len(items)} 片同尺寸阵列式独立墙肢/肋墙/景墙 ({key[0]:.2f}m × {key[1]:.2f}m)",
                        hint="若为建筑结构肋墙/柱墩/景墙阵列，建议归入柱图层或在 .planlean 中登记 SpecialConstruct waiver。",
                        details={"count": len(items), "length_m": key[0], "width_m": key[1]},
                    )
                )
            else:
                for _k, length, width, area, pt in items:
                    ces.append(
                        Counterexample(
                            theorem=thm.name,
                            code="ISOLATED_WALL",
                            severity=thm.severity,
                            level=lid,
                            location=pt,
                            message=f"孤立片墙 ({length:.2f}m × {width:.2f}m)，未与周边墙体/柱/幕墙或门洞相连",
                            hint="检查是否为残留废墙或未封闭隔墙；若是设计景墙/挡墙，可在 .planlean 中登记 SpecialConstruct waiver。",
                            details={"length_m": round(length, 3), "width_m": round(width, 3), "area_m2": round(area, 3)},
                        )
                    )

    has_err = any(c.severity == "error" for c in ces)
    status = "COUNTEREXAMPLE" if has_err else "QED"
    return TheoremResult(
        name=thm.name,
        tactic=thm.tactic,
        severity=thm.severity,
        status=status,
        formula=thm.formula,
        witness={"checked_levels": len(levels), "wall_network_components": total_components, "isolated_walls": sum(1 for c in ces if c.code == "ISOLATED_WALL")},
        counterexamples=ces,
        waived_count=waived,
    )


def tactic_prove_wall_continuity(
    levels: Dict[str, LevelModel], spec: PlanLeanSpec, thm: TheoremSpec
) -> TheoremResult:
    snap_tol = float(thm.tactic_args.get("snap_tol", spec.params.get("wall_snap_tol", 0.12)))
    gap_max = float(thm.tactic_args.get("gap_max", spec.params.get("wall_gap_max", 1.05)))
    ces: List[Counterexample] = []
    waived = 0
    total_caps = 0
    door_terminated = 0

    for lid, lv in levels.items():
        if lv.solid_envelope is None or lv.solid_envelope.is_empty:
            continue

        # Also check open unclosed polylines on cut-wall layers
        for ls, layer in lv.wall_open_lines:
            for ep in (ls.coords[0], ls.coords[-1]):
                pt = (float(ep[0]), float(ep[1]))
                if _is_waived(spec, lid, pt, "SpecialConstruct"):
                    waived += 1
                    continue
                if lv.solid_envelope.distance(Point(pt)) > snap_tol:
                    ces.append(
                        Counterexample(
                            theorem=thm.name,
                            code="OPEN_WALL_POLYLINE",
                            severity=thm.severity,
                            level=lid,
                            location=pt,
                            message=f"剖切墙体图层 {layer} 存在未闭合开放端点",
                            hint="将剖切墙体闭合为多边形并补全实心填充，防止漏填或墙体断口。",
                            details={"layer": layer},
                        )
                    )

        polys = _iter_polygons(lv.solid_envelope)
        # Collect door jamb points (both hinge and threshold endpoints)
        door_jamb_pts = []
        for d in lv.doors:
            cs = list(d.threshold.coords)
            door_jamb_pts.append(Point(cs[0]))
            door_jamb_pts.append(Point(cs[-1]))
            for h in d.hinges:
                door_jamb_pts.append(Point(h))

        stair_union = unary_union([st.bbox_poly for st in lv.stair_clusters]) if lv.stair_clusters else Polygon()
        elev_u = lv.elevator_union if lv.elevator_union is not None else Polygon()

        for poly in polys:
            # Only inspect end-caps on wall polygons (not pure square columns)
            if not lv.column_union.is_empty:
                if poly.intersection(lv.column_union.buffer(0.03)).area / max(poly.area, 1e-6) > 0.80:
                    continue
            caps = _extract_wall_end_caps(poly, min_thick=0.06, max_thick=0.85)
            for cap in caps:
                total_caps += 1
                mid = cap["mid"]
                mp = Point(mid)
                u_out = cap["u_out"]

                # Check if cap is a door jamb
                if any(mp.distance(jp) <= 0.35 for jp in door_jamb_pts):
                    door_terminated += 1
                    continue
                # Check if cap terminates at elevator shaft or stair outline
                if not elev_u.is_empty and mp.distance(elev_u) <= 0.25:
                    continue
                if not stair_union.is_empty and mp.distance(stair_union) <= 0.35:
                    continue
                # Check if cap is a tiny overshoot (handled specifically by wall_alignment, skip duplicate)
                if cap["stub_len"] < 0.65:
                    continue
                # Skip pure Glazing-to-Glazing curtain-wall mullion seams (only inspect real Wall end-caps!)
                if not lv.wall_only_union.is_empty and mp.distance(lv.wall_only_union) > 0.08:
                    continue
                if _is_waived(spec, lid, mid, "SpecialConstruct"):
                    waived += 1
                    continue

                # Ray-cast forward along u_out to see if there's an unclosed wall gap (tol..gap_max m)!
                min_gap = max(0.06, spec.tolerance)
                ray_start = (mid[0] + u_out[0] * 0.02, mid[1] + u_out[1] * 0.02)
                ray_end = (mid[0] + u_out[0] * (gap_max + 0.05), mid[1] + u_out[1] * (gap_max + 0.05))
                ray = LineString([ray_start, ray_end])
                hit = ray.intersection(lv.solid_envelope)
                if not hit.is_empty:
                    gap_dist = float(mp.distance(hit))
                    if min_gap <= gap_dist <= gap_max:
                        ces.append(
                            Counterexample(
                                theorem=thm.name,
                                code="UNCLOSED_WALL_GAP",
                                severity=thm.severity,
                                level=lid,
                                location=mid,
                                message=f"墙体断点/未闭合缺口：端头前方 {gap_dist:.2f}m 处存在对面墙体或柱体，但未连接且无门洞",
                                hint="检查房间围合是否漏墙或幕墙未连至转角柱/墙，延伸闭合或补全门洞。",
                                details={"gap_m": round(gap_dist, 3), "wall_thickness_m": round(cap["thickness"], 3)},
                            )
                        )
                        continue

                # Also check lateral/nearest wall gap within 0.02..0.60 m (non-collinear corner gap!)
                # Remove a small disk around cap to avoid measuring self-polygon
                other_solid = lv.solid_envelope.difference(mp.buffer(0.05))
                if not other_solid.is_empty:
                    # Check if a different component or distant boundary part is very close
                    pass

                # Check if this end-cap is on a thin interior wall (likely dangling open wall!)
                if not lv.wall_only_union.is_empty and mp.distance(lv.wall_only_union) < 0.08:
                    # Only flag as dangling if NOT an open corridor portal (check if perpendicular opposite wall is >= 1.15m away)
                    # Ray-cast up to 4.0 m to measure opening width
                    ray_wide = LineString([ray_start, (mid[0] + u_out[0] * 4.0, mid[1] + u_out[1] * 4.0)])
                    hit_wide = ray_wide.intersection(lv.solid_envelope)
                    open_span = float(mp.distance(hit_wide)) if not hit_wide.is_empty else 99.0
                    if open_span < 1.15:
                        ces.append(
                            Counterexample(
                                theorem=thm.name,
                                code="DANGLING_WALL_END",
                                severity="warning",
                                level=lid,
                                location=mid,
                                message=f"悬空墙端（前方净距 {open_span:.2f}m，无门洞或柱体收口）",
                                hint="核查是否为开放门厅/通道收口或未闭合房间墙体；若为刻意设计请在 .planlean 登记 waiver。",
                                details={"open_span_m": round(open_span, 3)},
                            )
                        )

    # Deduplicate nearby counterexamples (two facing caps across the same gap)
    dedup: List[Counterexample] = []
    for ce in ces:
        if any(
            d.level == ce.level and d.code == ce.code and math.hypot(d.location[0] - ce.location[0], d.location[1] - ce.location[1]) < 1.1
            for d in dedup
        ):
            continue
        dedup.append(ce)

    has_err = any(c.severity == "error" for c in dedup)
    status = "COUNTEREXAMPLE" if (has_err or (dedup and thm.severity != "error")) else ("QED" if not dedup else "COUNTEREXAMPLE")
    return TheoremResult(
        name=thm.name,
        tactic=thm.tactic,
        severity=thm.severity,
        status=status,
        formula=thm.formula,
        witness={"checked_end_caps": total_caps, "door_jamb_caps": door_terminated, "breaks_found": len(dedup)},
        counterexamples=dedup,
        waived_count=waived,
    )


def tactic_prove_wall_alignment(
    levels: Dict[str, LevelModel], spec: PlanLeanSpec, thm: TheoremSpec
) -> TheoremResult:
    ov_min = float(thm.tactic_args.get("overshoot_min", spec.params.get("wall_overshoot_min", 0.06)))
    ov_max = float(thm.tactic_args.get("overshoot_max", spec.params.get("wall_overshoot_max", 0.70)))
    ces: List[Counterexample] = []
    waived = 0
    overshoots = 0
    shaft_intrusions = 0

    for lid, lv in levels.items():
        if lv.solid_envelope is None or lv.solid_envelope.is_empty:
            continue

        # 1. Wall / Glazing intrusion into Elevator Shaft interior!
        for epoly, elayer in lv.elevator_polys:
            # Erode shaft inward by 0.25 m so perimeter shaft walls don't trigger, only interior intrusions!
            interior = epoly.buffer(-0.25)
            if interior.is_empty or interior.area < 0.3:
                continue
            intr = lv.solid_envelope.intersection(interior)
            if not intr.is_empty and intr.area > 0.03:
                c = intr.representative_point()
                pt = (float(c.x), float(c.y))
                if _is_waived(spec, lid, pt, "Shaft"):
                    waived += 1
                    continue
                shaft_intrusions += 1
                ces.append(
                    Counterexample(
                        theorem=thm.name,
                        code="WALL_SHAFT_INTRUSION",
                        severity="error",
                        level=lid,
                        location=pt,
                        message=f"墙体/幕墙穿入电梯井内部（侵入面积 {intr.area:.3f} m²）",
                        hint="在幕墙或隔墙绘制逻辑中对电梯井道范围做布尔扣减，确保井道内部净空。",
                        details={"intrusion_area_m2": round(intr.area, 4), "elev_layer": elayer},
                    )
                )

        # 2. Wall Overshoot Stubs (small protruding stub beyond an L/T corner without a door!)
        door_jamb_pts = []
        for d in lv.doors:
            cs = list(d.threshold.coords)
            door_jamb_pts.extend([Point(cs[0]), Point(cs[-1])])

        for poly in _iter_polygons(lv.solid_envelope):
            # Must be part of a real wall network (not a tiny standalone column/mullion post)
            if poly.area < 0.85:
                continue
            if not lv.column_union.is_empty:
                if poly.intersection(lv.column_union.buffer(0.03)).area / max(poly.area, 1e-6) > 0.80:
                    continue
            caps = _extract_wall_end_caps(poly, min_thick=0.06, max_thick=0.65)
            for cap in caps:
                sl = cap["stub_len"]
                if not (ov_min <= sl <= ov_max):
                    continue
                # True overshoot at an L/T junction: at least one side of the cap terminates at an inner concave corner
                # (skip symmetric standalone rectangles where both side_lens are equal and small)
                la, lb = cap["side_lens"]
                if abs(la - lb) < 0.03 and max(la, lb) < 0.75:
                    continue
                mid = cap["mid"]
                mp = Point(mid)
                # Legitimate door jamb return stub (e.g. 0.15-0.40 m doorframe shoulder next to door!)
                if any(mp.distance(jp) <= 0.40 for jp in door_jamb_pts):
                    continue
                # Skip structural mullions / glazing fin returns
                if not lv.wall_only_union.is_empty and mp.distance(lv.wall_only_union) > 0.08:
                    continue
                if _is_waived(spec, lid, mid, "SpecialConstruct"):
                    waived += 1
                    continue
                overshoots += 1
                ces.append(
                    Counterexample(
                        theorem=thm.name,
                        code="WALL_OVERSHOOT",
                        severity="warning",
                        level=lid,
                        location=mid,
                        message=f"墙体节点出头/错台（突出长度 {sl:.2f}m，墙厚 {cap['thickness']:.2f}m）",
                        hint="将墙体端头修剪齐平于相交外墙/柱边，避免墙体出头穿模。",
                        details={"stub_len_m": round(sl, 3), "thickness_m": round(cap["thickness"], 3)},
                    )
                )

    status = "QED" if not ces else "COUNTEREXAMPLE"
    return TheoremResult(
        name=thm.name,
        tactic=thm.tactic,
        severity=thm.severity,
        status=status,
        formula=thm.formula,
        witness={"shaft_intrusions": shaft_intrusions, "wall_overshoots": overshoots},
        counterexamples=ces,
        waived_count=waived,
    )


def tactic_prove_space_usability(
    levels: Dict[str, LevelModel], spec: PlanLeanSpec, thm: TheoremSpec
) -> TheoremResult:
    min_area = float(thm.tactic_args.get("min_area", spec.params.get("min_room_area", 1.50)))
    min_diam = float(thm.tactic_args.get("min_diam", spec.params.get("min_room_inscribed_diam", 0.80)))
    min_wall_gap = float(thm.tactic_args.get("min_wall_gap", spec.params.get("min_wall_pair_gap", 0.80)))
    min_overlap = float(thm.tactic_args.get("min_overlap", spec.params.get("min_wall_pair_overlap", 0.80)))

    ces: List[Counterexample] = []
    waived = 0
    sliver_count = 0
    close_wall_count = 0

    for lid, lv in levels.items():
        # 1. Check enclosed UnusableSliver spaces
        for sc in lv.spaces.values():
            if sc.role != "UnusableSliver":
                continue
            # Ignore micro numeric gaps (< 0.12 m^2) like glazing mullion cavities
            if sc.area < 0.12:
                continue
            # Ignore cavities inside stairwells or columns
            if any(st.bbox_poly.buffer(0.3).contains(Point(sc.inscribed_center)) for st in lv.stair_clusters):
                continue
            if _is_waived(spec, lid, sc.inscribed_center, "SpecialConstruct"):
                waived += 1
                continue
            sliver_count += 1
            ces.append(
                Counterexample(
                    theorem=thm.name,
                    code="UNUSABLE_ENCLOSED_SPACE",
                    severity=thm.severity,
                    level=lid,
                    location=sc.inscribed_center,
                    message=f"围合出不可用狭小空间（面积 {sc.area:.2f}m²，最大内切圆直径 {sc.inscribed_diam:.2f}m < {min_diam:.2f}m）",
                    hint="核查是否为墙体对位错缝、多余隔墙或夹缝；如为设备管井请标注“管井/风道”。",
                    details={"space_id": sc.space_id, "area_m2": round(sc.area, 3), "inscribed_diam_m": round(sc.inscribed_diam, 3), "labels": sc.labels},
                )
            )

        # 2. Detect facing parallel wall pairs creating unusable dead gaps (0.05 < gap < min_wall_gap)
        if lv.wall_only_union is None or lv.wall_only_union.is_empty:
            continue
        # Extract long wall face segments from wall_only_union boundary
        segs = []
        for poly in _iter_polygons(lv.wall_only_union):
            for ring in [poly.exterior] + list(poly.interiors):
                coords = list(ring.coords)
                for k in range(len(coords) - 1):
                    p0 = np.array(coords[k][:2], dtype=float)
                    p1 = np.array(coords[k + 1][:2], dtype=float)
                    v = p1 - p0
                    L = float(np.linalg.norm(v))
                    if L < min_overlap:
                        continue
                    u = v / L
                    # Determine outward normal pointing into open air (not into wall solid)
                    mid = 0.5 * (p0 + p1)
                    n1 = np.array([-u[1], u[0]])
                    t1 = Point(float(mid[0] + n1[0] * 0.03), float(mid[1] + n1[1] * 0.03))
                    n_out = n1 if not poly.contains(t1) else -n1
                    segs.append((p0, p1, u, n_out, L, mid))

        # Check pairs of nearly parallel segments facing each other across empty space
        seen_traps: List[Tuple[float, float]] = []
        stair_u = unary_union([st.bbox_poly for st in lv.stair_clusters]) if lv.stair_clusters else Polygon()
        elev_u = lv.elevator_union if lv.elevator_union is not None else Polygon()

        for i in range(len(segs)):
            p0a, p1a, ua, na, La, mida = segs[i]
            for j in range(i + 1, len(segs)):
                p0b, p1b, ub, nb, Lb, midb = segs[j]
                # Parallel check: |dot(ua, ub)| > 0.985 (~10 deg)
                if abs(float(np.dot(ua, ub))) < 0.985:
                    continue
                # Opposite outward normals (facing each other across gap): dot(na, nb) < -0.95
                if float(np.dot(na, nb)) > -0.95:
                    continue
                # Signed perpendicular distance along na from seg A to seg B
                gap = float(np.dot(midb - p0a, na))
                if not (0.05 < gap < min_wall_gap):
                    continue
                # Check longitudinal overlap along ua
                a0, a1 = 0.0, La
                b0 = float(np.dot(p0b - p0a, ua))
                b1 = float(np.dot(p1b - p0a, ua))
                ov_lo = max(a0, min(b0, b1))
                ov_hi = min(a1, max(b0, b1))
                ov_len = ov_hi - ov_lo
                if ov_len < min_overlap:
                    continue

                # Center of the narrow gap strip
                ov_mid_s = 0.5 * (ov_lo + ov_hi)
                gap_center = p0a + ua * ov_mid_s + na * (0.5 * gap)
                gc_pt = (float(gap_center[0]), float(gap_center[1]))
                gp = Point(gc_pt)

                # Must be in open air (not inside a solid wall/column/elevator/stair/glazing/MEPShaft)
                if lv.solid_envelope.contains(gp):
                    continue
                if not elev_u.is_empty and elev_u.buffer(0.2).contains(gp):
                    continue
                if not stair_u.is_empty and stair_u.buffer(0.3).contains(gp):
                    continue
                # Skip if inside a labeled MEP shaft or toilet stall / shower alcove
                in_mep = False
                for sc in lv.spaces.values():
                    if sc.polygon.contains(gp) and sc.role == "MEPShaft":
                        in_mep = True
                        break
                if in_mep:
                    continue
                if _is_waived(spec, lid, gc_pt, "SpecialConstruct"):
                    waived += 1
                    continue
                if any(math.hypot(gc_pt[0] - sx, gc_pt[1] - sy) < 1.2 for sx, sy in seen_traps):
                    continue
                seen_traps.append(gc_pt)
                close_wall_count += 1
                ces.append(
                    Counterexample(
                        theorem=thm.name,
                        code="NARROW_WALL_GAP_TRAP",
                        severity=thm.severity,
                        level=lid,
                        location=gc_pt,
                        message=f"平行双墙间距过近（净距 {gap:.2f}m < {min_wall_gap:.2f}m，重叠长 {ov_len:.2f}m），形成无法使用的狭缝死角",
                        hint="将相邻房间墙体合并共墙或拉齐贴边，避免制造无法通行的狭窄夹缝。",
                        details={"gap_m": round(gap, 3), "overlap_m": round(ov_len, 3)},
                    )
                )

    status = "QED" if not ces else "COUNTEREXAMPLE"
    return TheoremResult(
        name=thm.name,
        tactic=thm.tactic,
        severity=thm.severity,
        status=status,
        formula=thm.formula,
        witness={"unusable_slivers": sliver_count, "narrow_wall_gaps": close_wall_count},
        counterexamples=ces,
        waived_count=waived,
    )


def tactic_prove_door_topology(
    levels: Dict[str, LevelModel], spec: PlanLeanSpec, thm: TheoremSpec
) -> TheoremResult:
    min_w = float(thm.tactic_args.get("min_width", spec.params.get("min_door_width", 0.75)))
    ces: List[Counterexample] = []
    waived = 0
    total_doors = 0
    role_pair_counts: Dict[str, int] = defaultdict(int)

    ALLOWED_PAIRS = {
        frozenset({"Room", "Corridor"}),
        frozenset({"StairLanding", "Corridor"}),
        frozenset({"Corridor", "Corridor"}),
        frozenset({"Exterior", "Corridor"}),
        frozenset({"Exterior", "Room"}),
        frozenset({"StairLanding", "Exterior"}),
        frozenset({"Room", "Room"}),
    }

    for lid, lv in levels.items():
        elev_u = lv.elevator_union if lv.elevator_union is not None else Polygon()
        col_u = lv.column_union if lv.column_union is not None else Polygon()

        for d in lv.doors:
            total_doors += 1
            if _is_waived(spec, lid, d.midpoint, "Door"):
                waived += 1
                continue

            # 1. Clear width check
            if d.clear_width < min_w:
                ces.append(
                    Counterexample(
                        theorem=thm.name,
                        code="DOOR_TOO_NARROW",
                        severity="error",
                        level=lid,
                        location=d.midpoint,
                        message=f"门洞 {d.door_id} 净宽过窄 ({d.clear_width:.2f}m < {min_w:.2f}m)",
                        hint="按疏散与使用规范加宽门扇净宽（单扇 >= 0.80–0.90m，双扇 >= 1.50m）。",
                        details={"door_id": d.door_id, "clear_width_m": round(d.clear_width, 3)},
                    )
                )

            # 2. Swing collision with ElevatorShaft or Column
            swing_inner = d.swing_poly.buffer(-0.06)
            if not swing_inner.is_empty:
                if not elev_u.is_empty and swing_inner.intersects(elev_u):
                    inter_a = swing_inner.intersection(elev_u).area
                    if inter_a > 0.04:
                        ces.append(
                            Counterexample(
                                theorem=thm.name,
                                code="DOOR_SWING_CLASH_ELEVATOR",
                                severity="error",
                                level=lid,
                                location=d.midpoint,
                                message=f"门洞 {d.door_id} 开启扇与电梯井道碰撞（干涉面积 {inter_a:.2f}m²）",
                                hint="平移门位或改变开启方向，避让电梯井及候梯厅。",
                                details={"door_id": d.door_id, "clash_area_m2": round(inter_a, 3)},
                            )
                        )
                if not col_u.is_empty and swing_inner.intersects(col_u):
                    inter_a = swing_inner.intersection(col_u).area
                    if inter_a > 0.04:
                        ces.append(
                            Counterexample(
                                theorem=thm.name,
                                code="DOOR_SWING_CLASH_COLUMN",
                                severity="error",
                                level=lid,
                                location=d.midpoint,
                                message=f"门洞 {d.door_id} 开启扇与结构柱碰撞（干涉面积 {inter_a:.2f}m²）",
                                hint="调整门位以避开结构柱。",
                                details={"door_id": d.door_id, "clash_area_m2": round(inter_a, 3)},
                            )
                        )

            # 3. Portal connectivity grammar
            if d.space_a is None or d.space_b is None:
                ces.append(
                    Counterexample(
                        theorem=thm.name,
                        code="DOOR_BLOCKED_OR_ORPHAN",
                        severity="error",
                        level=lid,
                        location=d.midpoint,
                        message=f"门洞 {d.door_id} 一侧未连通有效可通行空间（A={d.role_a}, B={d.role_b}），可能直接顶墙或悬空",
                        hint="核查门洞是否在实墙上正确开洞，或门后是否被障碍物封堵。",
                        details={"door_id": d.door_id, "space_a": d.space_a, "space_b": d.space_b, "role_a": d.role_a, "role_b": d.role_b},
                    )
                )
                continue

            if d.space_a == d.space_b:
                # Check if door sits on a valid wall opening (both threshold ends touch solid_envelope within 0.35 m)
                # On ring corridors or open-foyer facades, closing a single door still leaves an alternate path around the ring!
                t_coords = list(d.threshold.coords)
                j0_ok = lv.solid_envelope.distance(Point(t_coords[0])) <= 0.35
                j1_ok = lv.solid_envelope.distance(Point(t_coords[-1])) <= 0.35
                if j0_ok and j1_ok and d.role_a in ("Corridor", "Exterior"):
                    # Check if door spans BuildingFootprint boundary (valid Exterior <-> Corridor facade door!)
                    if lv.building_envelope is not None:
                        nx_v, ny_v = d.normal
                        pa = Point(d.midpoint[0] + nx_v * 0.65, d.midpoint[1] + ny_v * 0.65)
                        pb = Point(d.midpoint[0] - nx_v * 0.65, d.midpoint[1] - ny_v * 0.65)
                        in_a = lv.building_envelope.contains(pa)
                        in_b = lv.building_envelope.contains(pb)
                        if in_a != in_b:
                            role_pair_counts["Corridor <-> Exterior"] += 1
                            continue
                    # Valid ring-corridor / zone-separator door (Corridor <-> Corridor)
                    role_pair_counts["Corridor <-> Corridor (Ring)"] += 1
                    continue
                ces.append(
                    Counterexample(
                        theorem=thm.name,
                        code="DOOR_SAME_SPACE_LOOP",
                        severity="warning",
                        level=lid,
                        location=d.midpoint,
                        message=f"门洞 {d.door_id} 两侧处于同一未分隔空间 ({d.space_a} / {d.role_a}) 且门垛未双侧落墙，可能存在邻墙未闭合缺口",
                        hint="检查该房间周边墙体是否完全闭合（若有漏墙/缺口，门内外会连通为同一空间）。",
                        details={"door_id": d.door_id, "space": d.space_a, "role": d.role_a, "jambs_ok": [j0_ok, j1_ok]},
                    )
                )
                continue

            pair = frozenset({d.role_a, d.role_b})
            pair_key = " <-> ".join(sorted([str(d.role_a), str(d.role_b)]))
            role_pair_counts[pair_key] += 1

            if pair not in ALLOWED_PAIRS:
                ces.append(
                    Counterexample(
                        theorem=thm.name,
                        code="DOOR_INVALID_ROLE_PAIR",
                        severity="error",
                        level=lid,
                        location=d.midpoint,
                        message=f"门洞 {d.door_id} 连接关系异常：{d.role_a} <-> {d.role_b}（非合法门连接文法）",
                        hint="门应连接 房间↔过道、楼梯平台↔过道、过道↔过道 或 室内↔室外，不应直通挑空洞口/不可用夹缝/电梯井。",
                        details={"door_id": d.door_id, "role_a": d.role_a, "role_b": d.role_b},
                    )
                )

    has_err = any(c.severity == "error" for c in ces)
    status = "COUNTEREXAMPLE" if (has_err or (ces and thm.severity != "error")) else ("QED" if not ces else "COUNTEREXAMPLE")
    return TheoremResult(
        name=thm.name,
        tactic=thm.tactic,
        severity=thm.severity,
        status=status,
        formula=thm.formula,
        witness={"total_doors": total_doors, "portal_role_histogram": dict(role_pair_counts)},
        counterexamples=ces,
        waived_count=waived,
    )


def tactic_prove_room_reachability(
    levels: Dict[str, LevelModel], spec: PlanLeanSpec, thm: TheoremSpec
) -> TheoremResult:
    ces: List[Counterexample] = []
    waived = 0
    total_rooms = 0
    reachable_rooms = 0

    for lid, lv in levels.items():
        G = lv.space_graph
        if G is None:
            continue
        # Roots of circulation on this floor: Exterior, StairLanding, or main Corridor with >= 2 doors / connected to Exterior/Stair
        roots = [
            sid for sid, sc in lv.spaces.items()
            if sc.role in ("Exterior", "StairLanding") and sid in G
        ]
        # On upper floors, corridors touching stair clusters are also vertical-core entry roots
        for sid, sc in lv.spaces.items():
            if sc.role == "Corridor" and sid in G:
                if any(st.bbox_poly.buffer(2.5).intersects(sc.polygon) for st in lv.stair_clusters):
                    roots.append(sid)
        # Fallback: largest corridor if floor has no exterior/stair detected
        if not roots:
            corrs = [sc for sc in lv.spaces.values() if sc.role == "Corridor" and sc.space_id in G]
            if corrs:
                roots.append(max(corrs, key=lambda c: c.area).space_id)

        reachable: Set[str] = set()
        for r_id in set(roots):
            if r_id in G:
                reachable |= nx.node_connected_component(G, r_id)

        for sid, sc in lv.spaces.items():
            if sc.role != "Room":
                continue
            # Skip solid architectural voids/pillars without label that look like structural cores (e.g. hollow tower cores with no doors & thick walls)
            total_rooms += 1
            if _is_waived(spec, lid, sc.inscribed_center, "Room"):
                waived += 1
                reachable_rooms += 1
                continue

            lbl = "/".join(sc.labels) if sc.labels else "(未标注房间)"
            if not sc.door_ids:
                ces.append(
                    Counterexample(
                        theorem=thm.name,
                        code="ROOM_NO_DOOR",
                        severity="error",
                        level=lid,
                        location=sc.inscribed_center,
                        message=f"封闭房间 {lbl} ({sc.area:.1f}m²) 缺少门洞，无法进入",
                        hint="为该功能房间补开门洞并连通至相邻过道；若为实心构造腔体或无功能区，应填实或删除。",
                        details={"space_id": sid, "area_m2": round(sc.area, 2), "labels": sc.labels},
                    )
                )
            elif sid not in reachable:
                ces.append(
                    Counterexample(
                        theorem=thm.name,
                        code="ROOM_UNREACHABLE",
                        severity="error",
                        level=lid,
                        location=sc.inscribed_center,
                        message=f"房间 {lbl} ({sc.area:.1f}m²) 虽有门但与主交通流线/入口/楼梯间不连通（孤岛空间）",
                        hint="核查其外侧过道或相邻房间是否被隔断封闭，打通连续可达路径。",
                        details={"space_id": sid, "area_m2": round(sc.area, 2), "labels": sc.labels, "doors": sc.door_ids},
                    )
                )
            else:
                reachable_rooms += 1
                if not sc.labels and sc.area >= 6.0:
                    ces.append(
                        Counterexample(
                            theorem=thm.name,
                            code="UNNAMED_ENCLOSED_ROOM",
                            severity="info",
                            level=lid,
                            location=sc.inscribed_center,
                            message=f"已封闭且开门的房间 ({sc.area:.1f}m²) 未标注功能名称",
                            hint="补充明确房间功能名称，若无功能需求应考虑取消以释放公共流线。",
                            details={"space_id": sid, "area_m2": round(sc.area, 2)},
                        )
                    )

    has_err = any(c.severity == "error" for c in ces)
    status = "COUNTEREXAMPLE" if has_err else "QED"
    return TheoremResult(
        name=thm.name,
        tactic=thm.tactic,
        severity=thm.severity,
        status=status,
        formula=thm.formula,
        witness={"total_usable_rooms": total_rooms, "reachable_rooms": reachable_rooms, "unreachable_or_doorless": sum(1 for c in ces if c.severity == "error")},
        counterexamples=ces,
        waived_count=waived,
    )


def tactic_prove_corridor_clearance(
    levels: Dict[str, LevelModel], spec: PlanLeanSpec, thm: TheoremSpec
) -> TheoremResult:
    min_w = float(thm.tactic_args.get("min_width", spec.params.get("min_corridor_width", 1.20)))
    r_erode = min_w * 0.5
    ces: List[Counterexample] = []
    waived = 0
    checked_corridors = 0

    for lid, lv in levels.items():
        # Check railing/barrier lines cutting across door thresholds
        if lv.railing_lines:
            rail_u = unary_union([ls for ls, _ in lv.railing_lines])
            for d in lv.doors:
                if d.threshold.intersects(rail_u):
                    if not _is_waived(spec, lid, d.midpoint, "Corridor"):
                        ces.append(
                            Counterexample(
                                theorem=thm.name,
                                code="RAILING_BLOCKS_DOOR",
                                severity="error",
                                level=lid,
                                location=d.midpoint,
                                message=f"栏杆线横穿门洞 {d.door_id} 通行门槛",
                                hint="在门洞/坡道口/楼梯平台入口处断开栏杆线。",
                                details={"door_id": d.door_id},
                            )
                        )

        # Morphological erosion check on Corridor polygons:
        # If doors incident to the same corridor become disconnected after buffer(-min_w/2), there is a pinch-point bottleneck!
        for sc in lv.spaces.values():
            if sc.role != "Corridor" or len(sc.door_ids) < 2:
                continue
            checked_corridors += 1
            eroded = sc.polygon.buffer(-r_erode)
            eroded_polys = _iter_polygons(eroded)
            if not eroded_polys:
                if not _is_waived(spec, lid, sc.inscribed_center, "Corridor"):
                    ces.append(
                        Counterexample(
                            theorem=thm.name,
                            code="CORRIDOR_TOO_NARROW",
                            severity=thm.severity,
                            level=lid,
                            location=sc.inscribed_center,
                            message=f"过道 {sc.space_id} 整体净宽不足 {min_w:.2f}m（最大内切圆直径仅 {sc.inscribed_diam:.2f}m）",
                            hint="加宽过道净宽以满足通行与疏散要求。",
                            details={"space_id": sc.space_id, "inscribed_diam_m": round(sc.inscribed_diam, 3)},
                        )
                    )
                continue

            # Map each door incident to sc onto which eroded component it touches (within r_erode + 0.35 m)
            comp_door_map: Dict[int, List[str]] = defaultdict(list)
            for did in sc.door_ids:
                d_obj = next((x for x in lv.doors if x.door_id == did), None)
                if d_obj is None:
                    continue
                mp = Point(d_obj.midpoint)
                best_ci = None
                best_dist = r_erode + 0.65
                for ci, ep in enumerate(eroded_polys):
                    dist = float(ep.distance(mp))
                    if dist < best_dist:
                        best_dist = dist
                        best_ci = ci
                if best_ci is not None:
                    comp_door_map[best_ci].append(did)

            if len(comp_door_map) > 1:
                # Find nearest points between the two largest disconnected passable components = exact bottleneck!
                comp_ids = sorted(comp_door_map.keys(), key=lambda i: eroded_polys[i].area, reverse=True)
                p_a, p_b = nearest_points(eroded_polys[comp_ids[0]], eroded_polys[comp_ids[1]])
                pinch = (0.5 * (p_a.x + p_b.x), 0.5 * (p_a.y + p_b.y))
                if not _is_waived(spec, lid, pinch, "Corridor"):
                    ces.append(
                        Counterexample(
                            theorem=thm.name,
                            code="CORRIDOR_BOTTLENECK",
                            severity=thm.severity,
                            level=lid,
                            location=pinch,
                            message=f"过道 {sc.space_id} 存在净宽小于 {min_w:.2f}m 的通行瓶颈，导致两端门洞被局部阻断",
                            hint="排查瓶颈处是否存在突出房体、结构柱或墙垛侵入过道，将其拉齐退让。",
                            details={
                                "space_id": sc.space_id,
                                "disconnected_components": len(comp_door_map),
                                "required_width_m": min_w,
                            },
                        )
                    )

    status = "QED" if not ces else "COUNTEREXAMPLE"
    return TheoremResult(
        name=thm.name,
        tactic=thm.tactic,
        severity=thm.severity,
        status=status,
        formula=thm.formula,
        witness={"checked_corridors": checked_corridors, "bottlenecks_or_blocks": len(ces)},
        counterexamples=ces,
        waived_count=waived,
    )


def tactic_prove_stair_continuity(
    levels: Dict[str, LevelModel], spec: PlanLeanSpec, thm: TheoremSpec
) -> TheoremResult:
    max_drift = float(thm.tactic_args.get("max_drift", spec.params.get("max_vertical_drift", 0.35)))
    only_up = bool(thm.tactic_args.get("only_up", spec.params.get("only_up_stair_arrow", True)))
    ces: List[Counterexample] = []
    waived = 0

    ordered_lids = list(levels.keys())
    # Cluster stairs vertically across floors into StairCores (by 2D footprint overlap / centroid distance <= 3.5 m)
    cores: List[Dict[str, Any]] = []
    for lid in ordered_lids:
        lv = levels[lid]
        for st in lv.stair_clusters:
            matched_core = None
            for core in cores:
                # Compare with previous floor footprints in this core
                for prev_st in core["members"].values():
                    inter = st.bbox_poly.intersection(prev_st.bbox_poly).area
                    union_a = st.bbox_poly.union(prev_st.bbox_poly).area
                    iou = inter / max(union_a, 1e-6)
                    cdist = math.hypot(st.centroid[0] - prev_st.centroid[0], st.centroid[1] - prev_st.centroid[1])
                    if iou > 0.12 or cdist < 3.5:
                        matched_core = core
                        break
                if matched_core is not None:
                    break
            if matched_core is None:
                cores.append({"id": f"StairCore_{len(cores)+1:02d}", "members": {lid: st}})
            else:
                # Keep largest cluster if multiple on same level
                if lid not in matched_core["members"] or st.bbox_poly.area > matched_core["members"][lid].bbox_poly.area:
                    matched_core["members"][lid] = st

    # Verify each StairCore across its served floors
    core_summaries = []
    for core in cores:
        cid = core["id"]
        served = [lid for lid in ordered_lids if lid in core["members"]]
        if not served:
            continue

        # 1. Check landing accessibility on every served floor
        for idx, lid in enumerate(served):
            lv = levels[lid]
            st = core["members"][lid]
            # Check if stair connects to at least one Corridor/Exterior/StairLanding space or Door within 2.0 m
            near_walkable = any(
                sc.role in ("Corridor", "Exterior", "StairLanding") and sc.polygon.distance(st.bbox_poly) <= 1.2
                for sc in lv.spaces.values()
            )
            near_door = any(d.threshold.distance(st.bbox_poly) <= 2.5 for d in lv.doors)
            if not near_walkable and not near_door:
                if not _is_waived(spec, lid, st.centroid, "Stair"):
                    ces.append(
                        Counterexample(
                            theorem=thm.name,
                            code="STAIR_LANDING_DISCONNECTED",
                            severity="error",
                            level=lid,
                            location=st.centroid,
                            message=f"{cid} 在 {lid} 层的到达平台未与可通行过道或门洞顺畅连通",
                            hint="延伸楼梯休息/到达平台并确保与室内门洞或公共走道对齐，清除阻挡平台的封口线。",
                            details={"core_id": cid, "stair_id": st.cluster_id},
                        )
                    )

            # 2. Check TArch / GB/T 50104 notation if multi-floor core (len(served) >= 2)
            if len(served) >= 2 and lv.stair_breaks is not None:
                expected_mode = "bottom" if idx == 0 else ("top" if idx == len(served) - 1 else "middle")
                if only_up and st.down_labels > 0:
                    ces.append(
                        Counterexample(
                            theorem=thm.name,
                            code="STAIR_FORBIDDEN_DOWN_LABEL",
                            severity="error",
                            level=lid,
                            location=st.centroid,
                            message=f"{cid} 在 {lid} 层检测到 {st.down_labels} 处“下”向楼梯标注（规范要求全图统一标“上”）",
                            hint="改为由低处指向高处的单向“上”箭头表达。",
                            details={"core_id": cid, "mode": expected_mode},
                        )
                    )
                # Only enforce break-line count if DXF actually uses a dedicated StairBreak layer
                has_break_layer = any(
                    _layer_matches(l, spec.bindings.get("StairBreak", ["A-STAIR-BREAK", "A-*-STAIR-BREAK"]))
                    for l in lv.layers
                )
                if has_break_layer:
                    if expected_mode == "bottom" and st.break_count != 1:
                        ces.append(
                            Counterexample(
                                theorem=thm.name,
                                code="STAIR_TARCH_BREAK_MISMATCH",
                                severity="warning",
                                level=lid,
                                location=st.centroid,
                                message=f"{cid} 在起始层 {lid} 应为单剖断线（1道），实测 {st.break_count} 道",
                                hint="按天正首层楼梯规范仅绘制第一跑45°单Z形剖断线及以下踏步，删除上方多余第二跑/空平台线。",
                                details={"core_id": cid, "expected_mode": "bottom", "expected_breaks": 1, "observed_breaks": st.break_count},
                            )
                        )
                    elif expected_mode == "middle" and st.break_count not in (1, 2):
                        ces.append(
                            Counterexample(
                                theorem=thm.name,
                                code="STAIR_TARCH_BREAK_MISMATCH",
                                severity="warning",
                                level=lid,
                                location=st.centroid,
                                message=f"{cid} 在中间层 {lid} 应为双剖断线（2道），实测 {st.break_count} 道",
                                hint="按天正中间层规范绘制两道平行45°Z形剖断线并打断中间踏步。",
                                details={"core_id": cid, "expected_mode": "middle", "expected_breaks": 2, "observed_breaks": st.break_count},
                            )
                        )
                    elif expected_mode == "top" and st.break_count != 0:
                        # If this is the highest provided floor AND break_count == 2, stair may continue to an unprovided Roof level!
                        is_highest_input = (lid == ordered_lids[-1])
                        if is_highest_input and st.break_count == 2:
                            ces.append(
                                Counterexample(
                                    theorem=thm.name,
                                    code="STAIR_CONTINUES_TO_ROOF",
                                    severity="info",
                                    level=lid,
                                    location=st.centroid,
                                    message=f"{cid} 在最高输入层 {lid} 保留双剖断线（2道），表明梯段继续上行至更高屋面/观景层",
                                    hint="若该楼梯终点即为本层，应取消剖断线改为顶层完整双跑；若直通屋顶请确认屋顶平面图到达口。",
                                    details={"core_id": cid, "observed_breaks": st.break_count},
                                )
                            )
                        else:
                            ces.append(
                                Counterexample(
                                    theorem=thm.name,
                                    code="STAIR_TARCH_BREAK_MISMATCH",
                                    severity="warning",
                                    level=lid,
                                    location=st.centroid,
                                    message=f"{cid} 在顶层 {lid} 不应设剖断线（0道），实测 {st.break_count} 道",
                                    hint="顶层楼梯完整绘制双跑与平台实线，不绘剖断线。",
                                    details={"core_id": cid, "expected_mode": "top", "expected_breaks": 0, "observed_breaks": st.break_count},
                                )
                            )

        core_summaries.append({"core_id": cid, "served_floors": served})

    # 3. Build Multi-Floor Building Circulation Graph & Prove Ground-to-Every-Room Reachability!
    BG = nx.Graph()
    for lid, lv in levels.items():
        if lv.space_graph is not None:
            for n, attrs in lv.space_graph.nodes(data=True):
                BG.add_node(n, level=lid, **attrs)
            for u, v, attrs in lv.space_graph.edges(data=True):
                BG.add_edge(u, v, **attrs)

    # Add cross-floor vertical stair edges between consecutive served floors
    vertical_edges = 0
    for core in cores:
        served = [lid for lid in ordered_lids if lid in core["members"]]
        for k in range(len(served) - 1):
            l1, l2 = served[k], served[k + 1]
            st1, st2 = core["members"][l1], core["members"][l2]
            # Find nearest walkable spaces to st1 on l1 and st2 on l2
            s1_list = [
                sc.space_id for sc in levels[l1].spaces.values()
                if sc.space_id in BG and sc.polygon.distance(st1.bbox_poly) <= 2.0
            ]
            s2_list = [
                sc.space_id for sc in levels[l2].spaces.values()
                if sc.space_id in BG and sc.polygon.distance(st2.bbox_poly) <= 2.0
            ]
            for a in s1_list:
                for b in s2_list:
                    BG.add_edge(a, b, via="stair", core_id=core["id"])
                    vertical_edges += 1

    # Also add vertical elevator edges where elevators exist on consecutive floors
    for k in range(len(ordered_lids) - 1):
        l1, l2 = ordered_lids[k], ordered_lids[k + 1]
        for ep1, _ in levels[l1].elevator_polys:
            for ep2, _ in levels[l2].elevator_polys:
                if ep1.distance(ep2) < 1.0:
                    s1_list = [sc.space_id for sc in levels[l1].spaces.values() if sc.space_id in BG and sc.polygon.distance(ep1) <= 2.0]
                    s2_list = [sc.space_id for sc in levels[l2].spaces.values() if sc.space_id in BG and sc.polygon.distance(ep2) <= 2.0]
                    for a in s1_list:
                        for b in s2_list:
                            BG.add_edge(a, b, via="elevator")
                            vertical_edges += 1

    ground_reachable_levels = []
    if ordered_lids:
        ground_lid = ordered_lids[0]
        ground_roots = [
            sc.space_id for sc in levels[ground_lid].spaces.values()
            if sc.role == "Exterior" and sc.space_id in BG
        ]
        if ground_roots:
            comp_ground: Set[str] = set()
            for r in ground_roots:
                comp_ground |= nx.node_connected_component(BG, r)
            for lid in ordered_lids:
                lvl_nodes = [n for n, a in BG.nodes(data=True) if a.get("level") == lid and a.get("role") in ("Corridor", "Room")]
                if any(n in comp_ground for n in lvl_nodes):
                    ground_reachable_levels.append(lid)
                elif lvl_nodes and len(ordered_lids) > 1:
                    # Upper floor completely disconnected from 1F Exterior!
                    c_pt = levels[lid].solid_envelope.centroid if levels[lid].solid_envelope else Point(0, 0)
                    ces.append(
                        Counterexample(
                            theorem=thm.name,
                            code="FLOOR_DISCONNECTED_FROM_GROUND",
                            severity="error",
                            level=lid,
                            location=(float(c_pt.x), float(c_pt.y)),
                            message=f"{lid} 层与首层室外入口之间未形成连续的跨层垂直交通通路",
                            hint="核查该层楼梯/电梯落位是否与下层对齐，以及楼梯到达平台是否连通室内过道。",
                            details={"level": lid, "ground_level": ground_lid},
                        )
                    )

    has_err = any(c.severity == "error" for c in ces)
    status = "COUNTEREXAMPLE" if (has_err or (ces and thm.severity != "error")) else ("QED" if not ces else "COUNTEREXAMPLE")
    return TheoremResult(
        name=thm.name,
        tactic=thm.tactic,
        severity=thm.severity,
        status=status,
        formula=thm.formula,
        witness={
            "stair_cores_detected": len(cores),
            "cores": core_summaries,
            "cross_floor_vertical_links": vertical_edges,
            "ground_reachable_levels": ground_reachable_levels,
        },
        counterexamples=ces,
        waived_count=waived,
    )


def tactic_prove_vertical_core_alignment(
    levels: Dict[str, LevelModel], spec: PlanLeanSpec, thm: TheoremSpec
) -> TheoremResult:
    max_drift = float(thm.tactic_args.get("max_drift", spec.params.get("max_vertical_drift", 0.35)))
    ces: List[Counterexample] = []
    ordered_lids = list(levels.keys())
    checked_pairs = 0

    if len(ordered_lids) < 2:
        return TheoremResult(
            name=thm.name, tactic=thm.tactic, severity=thm.severity, status="QED",
            formula=thm.formula, witness={"note": "Single level; cross-floor check trivially holds."},
        )

    # 1. Check Elevator vertical alignment
    for k in range(len(ordered_lids) - 1):
        l1, l2 = ordered_lids[k], ordered_lids[k + 1]
        for ep1, _ in levels[l1].elevator_polys:
            if not levels[l2].elevator_polys:
                continue
            c1 = ep1.centroid
            best_d = min(math.hypot(c1.x - ep2.centroid.x, c1.y - ep2.centroid.y) for ep2, _ in levels[l2].elevator_polys)
            checked_pairs += 1
            if best_d > max_drift and best_d < 8.0:
                ces.append(
                    Counterexample(
                        theorem=thm.name,
                        code="ELEVATOR_VERTICAL_DRIFT",
                        severity=thm.severity,
                        level=l2,
                        location=(float(c1.x), float(c1.y)),
                        message=f"电梯井在 {l1}->{l2} 存在 {best_d:.2f}m 水平错位（允许 <= {max_drift:.2f}m）",
                        hint="统一跨层电梯井道中心坐标，实现 0.000 m 垂直对位。",
                        details={"from": l1, "to": l2, "drift_m": round(best_d, 3)},
                    )
                )

    # 2. Check Wet Core (卫生间) alignment across consecutive floors (only if both floors have labeled toilets within 12m)
    WET_KW = ("男卫生间", "女卫生间", "男厕", "女厕")
    for k in range(len(ordered_lids) - 1):
        l1, l2 = ordered_lids[k], ordered_lids[k + 1]
        w1 = [sc for sc in levels[l1].spaces.values() if any(kw in " ".join(sc.labels) for kw in WET_KW)]
        w2 = [sc for sc in levels[l2].spaces.values() if any(kw in " ".join(sc.labels) for kw in WET_KW)]
        for s1 in w1:
            if not w2:
                continue
            # Check polygon overlap IoU with nearest wet room on l2
            best_s2 = min(w2, key=lambda x: s1.polygon.centroid.distance(x.polygon.centroid))
            inter = s1.polygon.intersection(best_s2.polygon).area
            min_a = min(s1.area, best_s2.area)
            overlap_ratio = inter / max(min_a, 1e-6)
            dist = float(s1.polygon.centroid.distance(best_s2.polygon.centroid))
            checked_pairs += 1
            if overlap_ratio < 0.35 and dist < 12.0:
                c = best_s2.polygon.centroid
                ces.append(
                    Counterexample(
                        theorem=thm.name,
                        code="WET_CORE_MISALIGNED",
                        severity=thm.severity,
                        level=l2,
                        location=(float(c.x), float(c.y)),
                        message=f"卫生间湿区在 {l1}->{l2} 重叠率仅 {overlap_ratio*100:.0f}%（质心偏移 {dist:.2f}m），建议垂直对位",
                        hint="优先使上下层卫生间共用轴跨与立管井，减少给排水转换。",
                        details={"from": l1, "to": l2, "overlap_ratio": round(overlap_ratio, 3), "centroid_dist_m": round(dist, 2)},
                    )
                )

    status = "QED" if not ces else "COUNTEREXAMPLE"
    return TheoremResult(
        name=thm.name,
        tactic=thm.tactic,
        severity=thm.severity,
        status=status,
        formula=thm.formula,
        witness={"checked_vertical_pairs": checked_pairs, "misalignments": len(ces)},
        counterexamples=ces,
    )


def tactic_prove_cad_hygiene(
    levels: Dict[str, LevelModel], spec: PlanLeanSpec, thm: TheoremSpec
) -> TheoremResult:
    only_up = bool(thm.tactic_args.get("only_up", spec.params.get("only_up_stair_arrow", True)))
    ces: List[Counterexample] = []
    summary = {}

    for lid, lv in levels.items():
        down_texts = [ta for ta in lv.all_texts if ta.text.strip() == "下" or "下（" in ta.text]
        summary[lid] = {
            "insunits": lv.insunits,
            "audit_errors": lv.audit_errors,
            "has_anno_mask": lv.has_anno_mask,
            "down_stair_texts": len(down_texts),
            "stair_hatches": lv.stair_hatches,
        }
        if lv.insunits != 6:
            ces.append(Counterexample(thm.name, "BAD_INSUNITS", "error", lid, (0.0, 0.0), f"$INSUNITS={lv.insunits}（应为 6=米）", "将 DXF 图形单位设为米制 ($INSUNITS=6)。"))
        if lv.audit_errors > 0:
            ces.append(Counterexample(thm.name, "DXF_AUDIT_ERROR", "error", lid, (0.0, 0.0), f"DXF 结构审计发现 {lv.audit_errors} 个错误", "修复非法实体并在原生 CAD 中执行 _AUDIT。"))
        if lv.has_anno_mask:
            ces.append(Counterexample(thm.name, "HAS_ANNO_MASK", "error", lid, (0.0, 0.0), "存在 A-ANNO-MASK 文字白底遮罩层", "移除文字白底遮罩层，保持主体图面线条连续。"))
        if only_up and down_texts:
            for dt in down_texts:
                ces.append(Counterexample(thm.name, "FORBIDDEN_DOWN_TEXT", "error", lid, dt.pos, f"发现禁止的“下”向楼梯标注：{dt.text}", "全图楼梯与台阶箭头统一由低指向高并仅标注“上”。"))
        if lv.stair_hatches > 0:
            ces.append(Counterexample(thm.name, "STAIR_CUT_HATCH", "error", lid, (0.0, 0.0), f"楼梯图层发现 {lv.stair_hatches} 个实黑填充（禁止踏步黑填）", "取消楼梯踏步剖切填充，保留真实梯段结构线。"))

    status = "QED" if not ces else "COUNTEREXAMPLE"
    return TheoremResult(
        name=thm.name,
        tactic=thm.tactic,
        severity=thm.severity,
        status=status,
        formula=thm.formula,
        witness=summary,
        counterexamples=ces,
    )


TACTIC_REGISTRY = {
    "prove_wall_no_isolated": tactic_prove_wall_no_isolated,
    "prove_wall_continuity": tactic_prove_wall_continuity,
    "prove_wall_alignment": tactic_prove_wall_alignment,
    "prove_space_usability": tactic_prove_space_usability,
    "prove_door_topology": tactic_prove_door_topology,
    "prove_room_reachability": tactic_prove_room_reachability,
    "prove_corridor_clearance": tactic_prove_corridor_clearance,
    "prove_stair_continuity": tactic_prove_stair_continuity,
    "prove_vertical_core_alignment": tactic_prove_vertical_core_alignment,
    "prove_cad_hygiene": tactic_prove_cad_hygiene,
}


# ============================================================================
# 7. Counterexample Overlay Renderer (PNG Visual Proof Map)
# ============================================================================

def render_level_overlay(lv: LevelModel, all_ces: List[Counterexample], out_png: Path) -> None:
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    from matplotlib.patches import Polygon as MplPoly

    plt.rcParams["font.sans-serif"] = ["Microsoft YaHei", "SimHei", "DejaVu Sans"]
    plt.rcParams["axes.unicode_minus"] = False

    fig, ax = plt.subplots(figsize=(14, 14), dpi=160)
    ax.set_aspect("equal")
    ax.set_facecolor("#FFFFFF")

    # 1. Draw Spaces by semantic role (subtle pastel tint)
    role_colors = {
        "Room": ("#E8F4FA", 0.55),
        "Corridor": ("#EEF8EE", 0.50),
        "StairLanding": ("#FFF3DC", 0.65),
        "UnusableSliver": ("#FFD6D6", 0.85),
        "MEPShaft": ("#E6E0F8", 0.65),
        "ElevatorShaft": ("#D8D8E8", 0.85),
        "Void": ("#F4F4F4", 0.35),
    }
    for sc in lv.spaces.values():
        if sc.role == "Exterior":
            continue
        col, alpha = role_colors.get(sc.role, ("#F0F0F0", 0.3))
        try:
            coords = np.array(sc.polygon.exterior.coords)
            ax.add_patch(MplPoly(coords, closed=True, facecolor=col, edgecolor="none", alpha=alpha, zorder=1))
        except Exception:
            pass

    # 2. Draw Solid Envelope (Walls / Glazing / Columns)
    for p, _ in lv.wall_polys:
        ax.add_patch(MplPoly(np.array(p.exterior.coords), closed=True, facecolor="#222222", edgecolor="#111111", lw=0.4, zorder=3))
    for p, _ in lv.glazing_polys:
        ax.add_patch(MplPoly(np.array(p.exterior.coords), closed=True, facecolor="#88B8D8", edgecolor="#2B5B84", lw=0.4, alpha=0.75, zorder=3))
    for p, _ in lv.column_polys:
        ax.add_patch(MplPoly(np.array(p.exterior.coords), closed=True, facecolor="#000000", edgecolor="#000000", lw=0.4, zorder=4))

    # 3. Draw Doors & Circulation Graph edges
    for d in lv.doors:
        xs, ys = d.threshold.xy
        ax.plot(xs, ys, color="#16A34A", lw=1.4, zorder=5)
    for st in lv.stair_clusters:
        xs, ys = st.bbox_poly.exterior.xy
        ax.plot(xs, ys, color="#D97706", lw=1.2, ls="--", zorder=5)

    # 4. Draw Counterexample markers
    lvl_ces = [c for c in all_ces if c.level == lv.level_id]
    for idx, ce in enumerate(lvl_ces, 1):
        x, y = ce.location
        color = "#DC2626" if ce.severity == "error" else ("#EA580C" if ce.severity == "warning" else "#2563EB")
        ax.scatter([x], [y], s=95, facecolors="none", edgecolors=color, linewidths=1.8, zorder=10)
        ax.annotate(
            f"#{idx} {ce.code}",
            xy=(x, y),
            xytext=(x + 1.2, y + 1.2),
            fontsize=6.5,
            color=color,
            weight="bold",
            bbox=dict(boxstyle="round,pad=0.18", fc="#FFFFFF", ec=color, alpha=0.88, lw=0.8),
            arrowprops=dict(arrowstyle="->", color=color, lw=0.8),
            zorder=11,
        )

    if lv.solid_envelope is not None and not lv.solid_envelope.is_empty:
        minx, miny, maxx, maxy = lv.solid_envelope.bounds
        pad = max(6.0, 0.06 * max(maxx - minx, maxy - miny))
        ax.set_xlim(minx - pad, maxx + pad)
        ax.set_ylim(miny - pad, maxy + pad)

    ax.set_title(
        f"PlanLean Verification Map — {lv.level_id} ({lv.dxf_path.name})\n"
        f"Spaces: {len(lv.spaces)} | Doors: {len(lv.doors)} | Stairs: {len(lv.stair_clusters)} | Counterexamples: {len(lvl_ces)}",
        fontsize=11,
    )
    ax.grid(True, linestyle=":", alpha=0.25)
    fig.tight_layout()
    fig.savefig(str(out_png), dpi=160)
    plt.close(fig)


# ============================================================================
# 8. Proof Runner & CLI
# ============================================================================

def run_verification(
    spec_path: Path,
    level_files: List[Tuple[str, Path]],
    out_dir: Optional[Path] = None,
    render_overlays: bool = False,
) -> Dict[str, Any]:
    spec = parse_planlean(spec_path.read_text(encoding="utf-8"))
    levels: Dict[str, LevelModel] = {}
    for lid, dxf_p in level_files:
        levels[lid] = lift_dxf_level(lid, dxf_p, spec)

    results: List[TheoremResult] = []
    all_ces: List[Counterexample] = []

    for thm in spec.theorems:
        fn = TACTIC_REGISTRY.get(thm.tactic)
        if fn is None:
            results.append(
                TheoremResult(
                    name=thm.name,
                    tactic=thm.tactic,
                    severity=thm.severity,
                    status="SKIPPED",
                    formula=thm.formula,
                    witness={"error": f"Unknown tactic: {thm.tactic}"},
                )
            )
            continue
        res = fn(levels, spec, thm)
        results.append(res)
        all_ces.extend(res.counterexamples)

    error_count = sum(1 for c in all_ces if c.severity == "error")
    warn_count = sum(1 for c in all_ces if c.severity == "warning")
    info_count = sum(1 for c in all_ces if c.severity == "info")
    overall_qed = (error_count == 0)

    level_stats = {}
    for lid, lv in levels.items():
        role_counts = defaultdict(int)
        for sc in lv.spaces.values():
            role_counts[sc.role] += 1
        level_stats[lid] = {
            "file": lv.dxf_path.name,
            "walls": len(lv.wall_polys),
            "glazing": len(lv.glazing_polys),
            "columns": len(lv.column_polys),
            "doors": len(lv.doors),
            "stair_clusters": len(lv.stair_clusters),
            "elevators": len(lv.elevator_polys),
            "spaces_by_role": dict(role_counts),
        }

    report = {
        "engine": "PlanLean v1.0",
        "spec": spec.name,
        "spec_file": str(spec_path),
        "overall_status": "QED" if overall_qed else "COUNTEREXAMPLE",
        "summary": {
            "levels_checked": len(levels),
            "theorems_total": len(results),
            "theorems_qed": sum(1 for r in results if r.status == "QED"),
            "theorems_failed": sum(1 for r in results if r.status == "COUNTEREXAMPLE"),
            "errors": error_count,
            "warnings": warn_count,
            "infos": info_count,
        },
        "levels": level_stats,
        "theorems": [r.to_dict() for r in results],
    }

    if out_dir is not None:
        out_dir.mkdir(parents=True, exist_ok=True)
        (out_dir / "planlean_proof.json").write_text(json.dumps(report, ensure_ascii=False, indent=2), encoding="utf-8")

        # Write Lean-style Markdown Proof Certificate
        md_lines = [
            f"# PlanLean Proof Certificate — `{spec.name}`",
            "",
            f"- **Overall Verdict**: `{'QED (ALL ERROR THEOREMS PROVED)' if overall_qed else 'COUNTEREXAMPLE FOUND'}`",
            f"- **Summary**: {report['summary']['theorems_qed']}/{report['summary']['theorems_total']} theorems QED | `{error_count}` errors · `{warn_count}` warnings · `{info_count}` info",
            "",
            "## Level Topological Summary",
            "",
            "| Level | DXF | Walls | Glazing | Doors | Stairs | Elevators | Spaces (by Role) |",
            "|---|---|---:|---:|---:|---:|---:|---|",
        ]
        for lid, st in level_stats.items():
            rc = ", ".join(f"{k}:{v}" for k, v in sorted(st["spaces_by_role"].items()))
            md_lines.append(f"| `{lid}` | `{st['file']}` | {st['walls']} | {st['glazing']} | {st['doors']} | {st['stair_clusters']} | {st['elevators']} | {rc} |")

        md_lines.extend(["", "## Theorem Proof Log", ""])
        for r in results:
            badge = "QED" if r.status == "QED" else "COUNTEREXAMPLE"
            md_lines.append(f"### `theorem {r.name}` — **{badge}** (`by {r.tactic}`)")
            md_lines.append(f"- **Formula**: `{r.formula}`")
            md_lines.append(f"- **Witness**: `{json.dumps(r.witness, ensure_ascii=False)}`")
            if r.counterexamples:
                md_lines.append(f"- **Counterexamples ({len(r.counterexamples)})**:")
                for ce in r.counterexamples[:25]:
                    md_lines.append(
                        f"  - `[{ce.severity.upper()}]` `{ce.level}` `{ce.code}` @ `({ce.location[0]:.2f}, {ce.location[1]:.2f})`: {ce.message} — *{ce.hint}*"
                    )
                if len(r.counterexamples) > 25:
                    md_lines.append(f"  - *(+{len(r.counterexamples) - 25} more in `planlean_proof.json`)*")
            md_lines.append("")

        (out_dir / "planlean_report.md").write_text("\n".join(md_lines), encoding="utf-8")

        if render_overlays:
            overlay_files = []
            for lid, lv in levels.items():
                op = out_dir / f"planlean_overlay_{lid}.png"
                render_level_overlay(lv, all_ces, op)
                overlay_files.append(str(op))
            report["overlays"] = overlay_files
            (out_dir / "planlean_proof.json").write_text(json.dumps(report, ensure_ascii=False, indent=2), encoding="utf-8")

    return report


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="PlanLean v1.0 Formal Architectural Floor Plan Verifier")
    parser.add_argument("--spec", required=True, help="Path to .planlean specification file")
    parser.add_argument("--levels", nargs="+", required=True, help="Ordered floor mappings, e.g. F1=01.dxf F2=02.dxf")
    parser.add_argument("--out-dir", default=None, help="Directory for proof JSON, Markdown report, and PNG overlays")
    parser.add_argument("--render-overlays", action="store_true", help="Render annotated PNG counterexample maps")
    args = parser.parse_args(argv)

    level_files: List[Tuple[str, Path]] = []
    for item in args.levels:
        if "=" in item:
            lid, p = item.split("=", 1)
            level_files.append((lid.strip(), Path(p.strip())))
        else:
            p = Path(item.strip())
            level_files.append((p.stem, p))

    out_dir = Path(args.out_dir) if args.out_dir else None
    report = run_verification(Path(args.spec), level_files, out_dir=out_dir, render_overlays=args.render_overlays)

    # Concise Lean-style stdout summary
    print(f"PlanLean v1.0 | spec {report['spec']} | overall: {report['overall_status']}")
    for t in report["theorems"]:
        print(f"  [{t['status']:14s}] theorem {t['name']:46s} | ces={t['counterexample_count']:3d} | {t['tactic']}")
    print(
        f"Total: {report['summary']['theorems_qed']}/{report['summary']['theorems_total']} QED | "
        f"errors={report['summary']['errors']}, warnings={report['summary']['warnings']}, info={report['summary']['infos']}"
    )
    return 0 if report["overall_status"] == "QED" else 1


if __name__ == "__main__":
    raise SystemExit(main())
