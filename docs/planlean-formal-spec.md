# PlanLean v1.0 — 建筑平面图纸形式化核查语言规范

`PlanLean` 是一套受 **Lean 4** 依赖类型与定理证明范式启发、面向 **二维建筑平面 CAD/DXF 图纸** 的声明式形式化核查语言与可执行证明引擎。

它填补了当前工具链的空白：商业 BIM 规则引擎（如 Solibri、IDS/mvdXML、W3C BOT+SHACL）强依赖重型三维语义 IFC 模型，无法直接校验二维 DXF 图纸；而传统 CAD 脚本仅检查语法审计与比例（`audit_errors`、纸幅、`MASKS=0`），对**流线断头、门洞冲突、墙体缺口、狭缝死角、跨层脱节**等建筑学本体错误完全失明。

---

## 1. 相关学术与开源生态定位

| 技术路线 / 代表项目 | 核心思想 | 对 PlanLean 的借鉴与差异 |
|---|---|---|
| **Lean 4** | 依赖类型 `structure`、全称/存在量词 `∀/∃`、证明策略 `by <tactic>`、显式证明证书（`QED` / 反例） | 借鉴其**声明式命题 + 策略分治 + 可机检证书**语法，但用计算几何与图论替代人工交互证明，实现一键自动核查 |
| **W3C BOT + RCC8 + SHACL** | 建筑拓扑本体（`Storey/Space/Element`）+ 区域连接演算（`EC/PO/TPP`）+ 图约束校验 | 借鉴其空间-构件本体映射（`bind`）与图连通性约束 |
| **Solibri Model Checker** (`SOL/202·208·247·252`) | 房间边界对位、无障碍门净空、局部通行净宽、连续无障碍路径 | 将四大核心规则集轻量化迁移到原生 2D DXF（无需 IFC 建模） |
| **TopologicPy** (`wassimj/topologicpy`) | 非流形拓扑（NMT）与空间-边界对偶图（Dual Graph） | 借鉴“以虚拟门坎闭合空间 → 提取拓扑面 → 还原门节点图”的二维空间剖分算法 |
| **Medial Axis / Explicit Corridor Map** | 对自由空间做中轴变换/形态学腐蚀检测连续净宽瓶颈 | 采用 `Corridor.buffer(-min_width/2)` 形态学腐蚀精确捕获通行瓶颈坐标 |
| **BERA / KBimCode / BIMRL / RASE** | 面向建筑法规的领域特定查询与例外（Exception）语法 | 引入 `waiver <id> : SpecialConstruct at (...)` 机制，允许对景墙、挡墙、特殊构造节点登记显式建筑例外 |

---

## 2. 领域类型系统（Architectural Type Ontology）

引擎将一组有序楼层 DXF（`F1, F2, ...`）自动提升（Lift）为带类型的建筑拓扑模型 `BuildingModel`：

```lean
structure Level where
  id            : String
  solidEnvelope : MultiPolygon   -- Walls ∪ Glazing(filled) ∪ Columns (mitre-joined)
  doors         : List Door      -- Reconstructed from ARC + Leaf, auto-paired DoubleDoor
  spaces        : List SpaceCell -- Partition of Domain \ (SolidEnvelope ∪ VirtualThresholds ∪ Elevators)
  stairClusters : List StairCluster
  elevators     : List Polygon
  spaceGraph    : Graph SpaceCell Door

inductive SpaceRole where
  | Exterior | Corridor | Room | StairLanding | ElevatorShaft | MEPShaft | Void | UnusableSliver

structure Door where
  id         : String
  isDouble   : Bool
  threshold  : LineString        -- Exact closed-leaf chord across wall opening
  swingPoly  : Polygon           -- Swept circular sector(s)
  clearWidth : Float
  spaceA     : Option SpaceCell
  spaceB     : Option SpaceCell
```

---

## 3. 语言文法（EBNF 概览）

`.planlean` 规范文件由五类顶层声明组成（支持 `--` 单行注释、`/- ... -/` 块注释、`/-- ... -/` 文档注释）：

1. **头声明**：`spec <Name> where`（含 `units := meters`、`tolerance := 0.05`）
2. **参数常量**：`param <name> : Float|Int|Bool := <value>`
3. **图层语义绑定**：`bind <Role> := layers ["glob1", "glob2", ...]`
   - 标准角色：`Wall`、`WallHatch`、`Glazing`、`Column`、`Door`、`Stair`、`StairBreak`、`StairArrow`、`Elevator`、`Railing`、`Void`、`SlabEdge`、`RoomLabel`、`Ignore`
4. **特殊构造豁免（Waiver）**：
   ```lean
   waiver SE_LandscapeFins : SpecialConstruct at (-15.0, -122.0, 75.0, -55.0) on *
     reason "屋顶花园东南侧 9 片通高建筑景墙"
   ```
   凡落入豁免包络框内的特定类别构件均标记为 `WAIVED` 而非误报错误，确保“除特殊构造和节点设计外”的严谨边界。
5. **定理声明**：
   ```lean
   theorem <name> [severity := error | warning | info] :
     <Lean-style proposition>
   by <tactic_name>(arg1 := val1, ...)
   ```

---

## 4. 内置证明策略库（10 大形式化核查策略）

### 域 A：交通空间连续性与跨层可达性
| 策略 (`by <tactic>`) | 形式化核查内容 | 典型反例码 (`code`) |
|---|---|---|
| `prove_door_topology` | 校验每樘门净宽、双侧空间拓扑合法性（`Room↔Corridor`、`StairLanding↔Corridor`、`Corridor↔Corridor`、`Exterior↔Corridor/Room` 等）以及门扇开启包络是否碰撞电梯井/结构柱 | `DOOR_TOO_NARROW`、`DOOR_SWING_CLASH_ELEVATOR`、`DOOR_SWING_CLASH_COLUMN`、`DOOR_BLOCKED_OR_ORPHAN`、`DOOR_SAME_SPACE_LOOP`、`DOOR_INVALID_ROLE_PAIR` |
| `prove_room_reachability` | 构建单层空间-门户无向图 $G_f$，证明每个可用封闭房间至少拥有 1 个门洞且与室外入口或竖向交通核连续可达；提示未命名房间 | `ROOM_NO_DOOR`、`ROOM_UNREACHABLE`、`UNNAMED_ENCLOSED_ROOM` |
| `prove_corridor_clearance` | 对可通行过道执行 `buffer(-min_width/2)` 形态学腐蚀，检测使两端门洞脱节的通行瓶颈；检查栏杆线是否横穿门洞 | `CORRIDOR_BOTTLENECK`、`CORRIDOR_TOO_NARROW`、`RAILING_BLOCKS_DOOR` |
| `prove_stair_continuity` | 跨层聚类识别每座 `StairCore`，核查各层平台是否连通走道/门洞、天正剖断线（首层=1、中间层=2、顶层=0）及零“下”标注，并构建**全楼跨层连通图**证明从首层室外可达每一上层 | `STAIR_LANDING_DISCONNECTED`、`STAIR_TARCH_BREAK_MISMATCH`、`STAIR_FORBIDDEN_DOWN_LABEL`、`FLOOR_DISCONNECTED_FROM_GROUND` |

### 域 B：墙体连续性、节点对位与围合空间可用性
| 策略 (`by <tactic>`) | 形式化核查内容 | 典型反例码 (`code`) |
|---|---|---|
| `prove_wall_no_isolated` | 检测游离于墙体/柱/幕墙/门洞网络之外的孤立片墙（自动将 $\ge 3$ 片同尺寸阵列式肋墙/景墙归类为 `INFO` 建议建 `waiver` 或归入柱层） | `ISOLATED_WALL`、`REPEATED_STRUCTURAL_FIN_ARRAY` |
| `prove_wall_continuity` | 保留锐角（`join_style=2`）提取所有真实暴露墙端面（end-cap），沿端面外法向射线投射检测未闭合断点缺口（`0.02..1.05 m`）与悬空墙端，并查开放剖切多段线 | `UNCLOSED_WALL_GAP`、`DANGLING_WALL_END`、`OPEN_WALL_POLYLINE` |
| `prove_wall_alignment` | 核查墙体/幕墙是否侵入电梯井道内部净空，并检测 L/T 转角处的短出头错台（`0.06..0.70 m`） | `WALL_SHAFT_INTRUSION`、`WALL_OVERSHOOT` |
| `prove_space_usability` | 用 GEOS `maximum_inscribed_circle` 检测围合不可用狭小空间（排除已标注管井/风道）；检测间距过近（`0.05..0.80 m`）的平行对向双墙死角 | `UNUSABLE_ENCLOSED_SPACE`、`NARROW_WALL_GAP_TRAP` |

### 域 C：跨层核心对位与制图洁净度
| 策略 (`by <tactic>`) | 形式化核查内容 | 典型反例码 (`code`) |
|---|---|---|
| `prove_vertical_core_alignment` | 校验相邻楼层电梯井与卫生间湿区的垂直重合度与中心漂移 | `ELEVATOR_VERTICAL_DRIFT`、`WET_CORE_MISALIGNED` |
| `prove_cad_hygiene` | 校验 `$INSUNITS=6`、0 审计错误、0 `A-ANNO-MASK`、0 “下”字楼梯标注、0 楼梯剖切黑填 | `BAD_INSUNITS`、`DXF_AUDIT_ERROR`、`HAS_ANNO_MASK`、`FORBIDDEN_DOWN_TEXT`、`STAIR_CUT_HATCH` |

---

## 5. 标准命令行调用与出图门禁

在生成可编辑 DXF 后、批量打印交付 PDF 之前，必须运行 PlanLean 核查门禁：

```bash
python -B scripts/planlean_checker.py \
  --spec assets/default_arch_rules.planlean \
  --levels F1=01_F1.dxf F2=02_F2.dxf F3=03_F3.dxf F4=04_F4.dxf \
  --out-dir ./planlean_qa \
  --render-overlays
```

输出产物：
- `planlean_proof.json`：结构化机器可读证明证书（写入 `plan-manifest.json` 的 `checks[]`）。
- `planlean_report.md`：人类可读的 Lean 风格证明日志（含反例精确坐标与修复建议）。
- `planlean_overlay_<Level>.png`：叠加空间角色底色与红/橙反例圆圈坐标的视觉核查图，可直接用 `read_file` 复核。

**放行规则**：
- 所有 `[severity := error]` 定理须达到 **`QED`**（或针对明确设计构造登记可追溯的 `waiver`），方可进入最终 DWG/PDF 出版与合订交付；
- `[severity := warning]` 反例须逐条核查局部放大图并在报告中给出处置说明（修复或确认合理）。
