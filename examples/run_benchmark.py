#!/usr/bin/env python3
"""
Standalone Reproducible Benchmark for PlanLean v1.0.

Generates two 2-story DXF test suites under examples/benchmark_out/:
  1. Clean Baseline (F1 + F2): Must prove 10/10 theorems QED (0 errors, 0 warnings).
  2. Fault-Injected (F1 + F2): Injects 9 real-world architectural defects observed across
     multi-round CAD drafting sessions and verifies 100% detection across 12 defect classes.
"""

from __future__ import annotations

import math
import sys
from pathlib import Path

import ezdxf

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT))
from planlean import run_verification


def add_wall_rect(msp, x0, y0, x1, y1, layer="A-WALL-CUT", hatch_layer="A-WALL-FILL"):
    pts = [(x0, y0), (x1, y0), (x1, y1), (x0, y1)]
    msp.add_lwpolyline(pts, close=True, dxfattribs={"layer": layer})
    if hatch_layer:
        h = msp.add_hatch(dxfattribs={"layer": hatch_layer})
        h.paths.add_polyline_path(pts, is_closed=True)


def add_door(msp, hinge_x, hinge_y, width, thresh_deg, open_deg, layer="A-DOOR", arc_layer="A-DOOR-ARC"):
    ox = hinge_x + width * math.cos(math.radians(open_deg))
    oy = hinge_y + width * math.sin(math.radians(open_deg))
    msp.add_lwpolyline([(hinge_x, hinge_y), (ox, oy)], dxfattribs={"layer": layer})
    a0 = min(thresh_deg, open_deg)
    a1 = max(thresh_deg, open_deg)
    if a1 - a0 > 180:
        a0, a1 = a1, a0 + 360
    msp.add_arc((hinge_x, hinge_y), radius=width, start_angle=a0, end_angle=a1, dxfattribs={"layer": arc_layer})


def add_stair_block(msp, x0, y0, x1, y1, mode="bottom", bad_down_label=False, bad_breaks=None):
    msp.add_lwpolyline([(x0, y0), (x1, y0)], dxfattribs={"layer": "A-STAIR-OUTLINE"})
    msp.add_lwpolyline([(x0, y1), (x1, y1)], dxfattribs={"layer": "A-STAIR-OUTLINE"})
    for k in range(1, 8):
        x = x0 + (x1 - x0) * k / 8.0
        msp.add_lwpolyline([(x, y0), (x, y1)], dxfattribs={"layer": "A-STAIR-VIS"})
    n_brk = bad_breaks if bad_breaks is not None else (1 if mode == "bottom" else (2 if mode == "middle" else 0))
    for b in range(n_brk):
        xb = x0 + (x1 - x0) * (0.45 + 0.12 * b)
        msp.add_lwpolyline([(xb - 0.2, y0), (xb + 0.2, y1)], dxfattribs={"layer": "A-STAIR-BREAK"})
    ym = 0.5 * (y0 + y1)
    msp.add_lwpolyline([(x0 + 0.3, ym), (x1 - 0.3, ym)], dxfattribs={"layer": "A-STAIR-ARROW"})
    lbl = "下" if bad_down_label else "上"
    msp.add_text(lbl, dxfattribs={"layer": "A-STAIR-ARROW", "height": 0.4, "insert": (x0 + 0.5, ym)})


def build_clean_floor(path: Path, floor: str):
    doc = ezdxf.new("R2018")
    doc.header["$INSUNITS"] = 6
    msp = doc.modelspace()
    for l in [
        "A-WALL-CUT", "A-WALL-FILL", "A-PART-WALL", "A-PART-FILL",
        "A-DOOR", "A-DOOR-ARC", "A-COL-CUT", "A-ELEV",
        "A-STAIR-OUTLINE", "A-STAIR-VIS", "A-STAIR-BREAK", "A-STAIR-ARROW",
        "A-ANNO-TEXT",
    ]:
        doc.layers.add(l)

    t = 0.24
    add_wall_rect(msp, 0, 0, t, 12)
    add_wall_rect(msp, 20 - t, 0, 20, 12)
    add_wall_rect(msp, 0, 12 - t, 20, 12)
    if floor == "F1":
        add_wall_rect(msp, 0, 0, 9.0, t)
        add_wall_rect(msp, 10.6, 0, 20, t)
        add_door(msp, 9.0, t / 2, 1.6, 0.0, 90.0)
    else:
        add_wall_rect(msp, 0, 0, 20, t)

    # North wing rooms + stair core + elevator shaft
    add_wall_rect(msp, 0, 7.5, 2.5, 7.5 + t, "A-PART-WALL", "A-PART-FILL")
    add_wall_rect(msp, 3.5, 7.5, 9.0, 7.5 + t, "A-PART-WALL", "A-PART-FILL")
    add_wall_rect(msp, 10.0, 7.5, 13.0 + t, 7.5 + t, "A-PART-WALL", "A-PART-FILL")
    add_door(msp, 2.5, 7.5 + t / 2, 1.0, 0.0, 90.0)
    add_door(msp, 9.0, 7.5 + t / 2, 1.0, 0.0, 90.0)
    add_wall_rect(msp, 6.5, 7.5, 6.5 + t, 12.0, "A-PART-WALL", "A-PART-FILL")
    add_wall_rect(msp, 13.0, 7.5, 13.0 + t, 12.0, "A-PART-WALL", "A-PART-FILL")

    add_stair_block(msp, 13.4, 8.2, 17.2, 11.6, mode=("bottom" if floor == "F1" else "top"))
    msp.add_lwpolyline([(17.6, 9.2), (19.7, 9.2), (19.7, 11.7), (17.6, 11.7)], close=True, dxfattribs={"layer": "A-ELEV"})

    # South wing rooms flanking central entrance foyer
    add_wall_rect(msp, 0, 4.5 - t, 3.0, 4.5, "A-PART-WALL", "A-PART-FILL")
    add_wall_rect(msp, 4.0, 4.5 - t, 7.5 + t, 4.5, "A-PART-WALL", "A-PART-FILL")
    add_wall_rect(msp, 7.5, 0, 7.5 + t, 4.5, "A-PART-WALL", "A-PART-FILL")
    add_door(msp, 3.0, 4.5 - t / 2, 1.0, 0.0, -90.0)

    add_wall_rect(msp, 12.5, 0, 12.5 + t, 4.5, "A-PART-WALL", "A-PART-FILL")
    add_wall_rect(msp, 12.5, 4.5 - t, 15.0, 4.5, "A-PART-WALL", "A-PART-FILL")
    add_wall_rect(msp, 16.0, 4.5 - t, 20.0, 4.5, "A-PART-WALL", "A-PART-FILL")
    add_door(msp, 15.0, 4.5 - t / 2, 1.0, 0.0, -90.0)

    msp.add_text("办公室", dxfattribs={"layer": "A-ANNO-TEXT", "height": 0.4, "insert": (3.0, 9.8)})
    msp.add_text("男卫生间", dxfattribs={"layer": "A-ANNO-TEXT", "height": 0.4, "insert": (9.5, 9.8)})
    msp.add_text("公共过道", dxfattribs={"layer": "A-ANNO-TEXT", "height": 0.4, "insert": (10.0, 6.0)})
    msp.add_text("会议室", dxfattribs={"layer": "A-ANNO-TEXT", "height": 0.4, "insert": (3.5, 2.2)})
    msp.add_text("设备间", dxfattribs={"layer": "A-ANNO-TEXT", "height": 0.4, "insert": (16.0, 2.2)})

    doc.saveas(str(path))
    return doc


def build_faulty_f1(path: Path):
    doc = build_clean_floor(path, "F1")
    msp = doc.modelspace()
    t = 0.24

    # 1. Isolated floating wall stub in corridor
    add_wall_rect(msp, 9.2, 5.5, 11.2, 5.5 + t, "A-PART-WALL", "A-PART-FILL")
    # 2. Unclosed wall gap (0.56 m gap)
    add_wall_rect(msp, 5.2, 0.24, 5.2 + t, 3.70, "A-PART-WALL", "A-PART-FILL")
    # 3. Wall overshoot stub (0.45 m protruding past corner)
    add_wall_rect(msp, 7.5, 4.5, 7.5 + t, 4.95, "A-PART-WALL", "A-PART-FILL")
    # 4. Wall slicing through elevator shaft interior
    add_wall_rect(msp, 17.4, 10.3, 19.8, 10.3 + t, "A-WALL-CUT", "A-WALL-FILL")
    # 5. Parallel close-wall trap (0.46 m unusable dead space)
    add_wall_rect(msp, 18.0, 0.24, 18.0 + t, 4.26, "A-PART-WALL", "A-PART-FILL")
    add_wall_rect(msp, 18.70, 0.24, 18.70 + t, 4.26, "A-PART-WALL", "A-PART-FILL")
    # 6. Doorless sealed storage room
    add_wall_rect(msp, 0.24, 0.24, 2.5, 0.24 + t, "A-PART-WALL", "A-PART-FILL")
    add_wall_rect(msp, 2.5 - t, 0.24, 2.5, 2.4, "A-PART-WALL", "A-PART-FILL")
    add_wall_rect(msp, 0.24, 2.4 - t, 2.5, 2.4, "A-PART-WALL", "A-PART-FILL")
    msp.add_text("无门储藏室", dxfattribs={"layer": "A-ANNO-TEXT", "height": 0.35, "insert": (1.2, 1.3)})
    # 7. Door colliding with elevator shaft
    add_door(msp, 17.6, 9.6, 1.1, 90.0, 0.0)
    # 8. Corridor bottleneck (< 1.20 m clear passable width)
    add_wall_rect(msp, 11.8, 4.5, 12.1, 6.8, "A-PART-WALL", "A-PART-FILL")
    # 9. Forbidden downward stair label
    msp.add_text("下", dxfattribs={"layer": "A-STAIR-ARROW", "height": 0.4, "insert": (15.0, 9.5)})

    doc.saveas(str(path))


def main() -> int:
    out_root = REPO_ROOT / "examples" / "benchmark_out"
    out_root.mkdir(parents=True, exist_ok=True)
    spec = REPO_ROOT / "rules" / "default_arch_rules.planlean"

    c1, c2 = out_root / "clean_F1.dxf", out_root / "clean_F2.dxf"
    build_clean_floor(c1, "F1")
    build_clean_floor(c2, "F2")
    r_clean = run_verification(spec, [("F1", c1), ("F2", c2)], out_dir=out_root / "clean_report", render_overlays=True)
    print(f"[Suite 1: Clean Baseline]   {r_clean['overall_status']} | {r_clean['summary']}")
    assert r_clean["overall_status"] == "QED" and r_clean["summary"]["errors"] == 0 and r_clean["summary"]["warnings"] == 0

    f1 = out_root / "faulty_F1.dxf"
    build_faulty_f1(f1)
    r_fault = run_verification(spec, [("F1", f1), ("F2", c2)], out_dir=out_root / "faulty_report", render_overlays=True)
    codes = sorted({ce["code"] for t in r_fault["theorems"] for ce in t["counterexamples"]})
    print(f"[Suite 2: Fault-Injected]  {r_fault['overall_status']} | {r_fault['summary']}")
    print(f"Detected {len(codes)} defect classes: {codes}")
    expected = {
        "CORRIDOR_BOTTLENECK",
        "DOOR_INVALID_ROLE_PAIR",
        "DOOR_SWING_CLASH_ELEVATOR",
        "FORBIDDEN_DOWN_TEXT",
        "ISOLATED_WALL",
        "NARROW_WALL_GAP_TRAP",
        "ROOM_NO_DOOR",
        "STAIR_FORBIDDEN_DOWN_LABEL",
        "UNCLOSED_WALL_GAP",
        "UNUSABLE_ENCLOSED_SPACE",
        "WALL_OVERSHOOT",
        "WALL_SHAFT_INTRUSION",
    }
    missing = expected - set(codes)
    assert not missing, f"Missing expected detections: {missing}"
    print("Benchmark PASSED (Clean 10/10 QED + Fault-Injected 12/12 defect classes detected).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
