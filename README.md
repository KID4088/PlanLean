# PlanLean & Architectural Plan Generation Skill

> **面向二维建筑平面 CAD/DXF 图纸的类 Lean 形式化核查语言、可执行拓扑证明引擎与工程级建筑平面生成规范（Skill v2.0）**
>
> *A Lean 4-inspired formal verification DSL, executable computational-geometry proof engine, and production-grade architectural floor-plan drafting skill for multi-story CAD/DXF drawings.*

---

## 为什么需要 PlanLean？（Motivation）

在 AI 辅助建筑制图与多轮 CAD 修订实践中，传统自动化校验脚本通常只检查**出版语法**（如 DXF 审计 0 错误、米制单位、比例尺误差、文字遮罩等），对**建筑空间本体逻辑**完全失明——导致图纸即便通过了脚本检查，仍频繁出现：

- **交通流线断链**：封闭房间漏开门、门扇撞电梯井/结构柱、楼梯到达平台未延伸并包容室内门洞、栏杆或板洞封口线横穿入口、首层楼梯反复多画折断线以上多余第二跑/尾线；
- **墙体连续性与空间缺陷**：异形转角或房间墙体未闭合留缺口、孤立残留短墙、L/T 节点出头或穿模、幕墙/隔墙斜穿电梯井道、平行双墙距离过近制造无法使用的狭缝死角。

与此同时，现有商业 BIM 核查工具（如 Solibri、IDS/mvdXML、W3C BOT+SHACL）强依赖重型三维语义 IFC 模型，无法直接作用于原生 2D DXF 平面图纸。

**PlanLean** 结合了 **Lean 4 声明式定理/反例证明范式**、**W3C BOT + RCC8 空间本体思想**、**Topologic 对偶图剖分** 与 **形态学腐蚀（Medial Axis / Clearance）算法**，实现直接对多楼层 2D DXF 平面图纸进行一键形式化核查与可视化反例定位。

---

## 核心特性（Key Features）

### 1. 类 Lean 声明式形式化语言（`.planlean`）

```lean
spec StandardArchitecturalPlan where
  units     := meters
  tolerance := 0.05

param min_corridor_width      : Float := 1.20
param min_wall_pair_gap       : Float := 0.80
param min_room_inscribed_diam : Float := 0.80

-- 图层到建筑本体的语义绑定
bind Wall      := layers ["A-WALL-CUT", "A-PART-WALL", "A-CUT-WALL", "A-*-CUT-STRUCT"]
bind Glazing   := layers ["A-WIND-DBL", "A-GLAZ-DOUBLE", "A-*-CUT-GLASS"]
bind Door      := layers ["A-DOOR", "A-DOOR-ARC", "A-*-VIS-DOOR"]
bind Stair     := layers ["A-STAIR", "A-STAIR-OUTLINE", "A-STAIR-VIS", "A-*-VIS-STAIR"]
bind Elevator  := layers ["A-ELEV*"]

-- 显式特殊构造豁免（如景墙、挡墙、特殊节点设计）
waiver SE_LandscapeFins : SpecialConstruct at (-15.0, -122.0, 75.0, -55.0) on *
  reason "建筑立面/屋顶花园通高景墙阵列"

-- 定理 1：门洞连接文法与开启碰撞自由
theorem door_portal_grammar [severity := error] :
  ∀ f : Level, ∀ d : Door f,
    ClearWidth d ≥ min_door_width ∧
    ConnectsDistinctSpaces d ∧
    AllowedPortalRoles d { (Room, Corridor), (StairLanding, Corridor), (Corridor, Corridor),
                           (Exterior, Corridor), (Exterior, Room), (Room, Room) } ∧
    ¬IntersectsSwing d (ElevatorShaft f) ∧
    ¬IntersectsSwing d (Column f)
by prove_door_topology(min_width := min_door_width)

-- 定理 2：墙体端头连续性与未闭合缺口检测
theorem wall_endpoint_continuity [severity := error] :
  ∀ f : Level, ∀ w : WallSegment f, ∀ ep ∈ Endpoints w,
    TerminatedAtStructureOrPortal ep (snap_tol := wall_snap_tol, gap_max := wall_gap_max) ∨
    Waived ep SpecialConstruct
by prove_wall_continuity(snap_tol := wall_snap_tol, gap_max := wall_gap_max)
```

### 2. 三大形式化核查域（10 条内置证明策略）

| 核查域 | 内置证明策略 | 核心核查内容与典型反例 |
|---|---|---|
| **A. 交通连续性与跨层可达性** | `prove_door_topology`<br>`prove_room_reachability`<br>`prove_corridor_clearance`<br>`prove_stair_continuity` | 门净宽与合法连接文法（房间↔过道、楼梯平台↔过道、过道↔过道等）、门扇撞电梯井/柱；每个可用房间有门且从入口/核心筒连续可达；过道形态学腐蚀瓶颈（`<1.20 m`）与栏杆封口；跨层楼梯聚类、平台可达性、天正剖断线（首层=1/中间层=2/顶层=0，全图仅标“上”）与**全楼跨层连通图**证明。 |
| **B. 墙体连续性、对位与空间可用性** | `prove_wall_no_isolated`<br>`prove_wall_continuity`<br>`prove_wall_alignment`<br>`prove_space_usability` | 锐角合并（`join_style=2`）提取真实墙端面：零孤立片墙（自动识别阵列式结构肋墙/景墙并支持 `waiver` 豁免）、零未闭合缺口（`0.06–1.05 m`）与悬空墙端、零电梯井穿墙侵入、零 L/T 转角短出头；最大内切圆检测不可用狭小空间，以及间距过近（`<0.80 m`）的平行双墙死角夹缝。 |
| **C. 跨层核心对位与 CAD 洁净度** | `prove_vertical_core_alignment`<br>`prove_cad_hygiene` | 跨层电梯井与卫生间湿区垂直重合度；米制 `$INSUNITS=6`、0 审计错误、0 `A-ANNO-MASK`、0 “下”向楼梯标注、0 楼梯踏步实黑填充。 |

### 3. 可视化反例证明图（Benchmark Showcase）

内置双层建筑基准测试（[`examples/run_benchmark.py`](examples/run_benchmark.py)）：
- **洁净双层基线**：**10/10 定理 `QED`**（`0 errors · 0 warnings`）；
- **故障注入测试**（注入 9 类实战高频故障）：一次性精准捕获全部 **12 类反例**并标注精确坐标（孤立片墙、未闭合缺口 `0.56 m`、墙体出头 `0.45 m`、电梯井穿墙、平行双墙 `0.46 m` 死角、无门封闭房、门撞电梯井、过道瓶颈与“下”向标注）。

| 洁净基线（10/10 `QED`） | 故障注入反例定位（12/12 精准捕获） |
| :---: | :---: |
| ![Clean Baseline](docs/images/benchmark_clean_F1.png) | ![Fault-Injected Counterexamples](docs/images/benchmark_faulty_F1.png) |

---

## 仓库结构（Repository Structure）

```text
.
├── planlean/
│   ├── __init__.py                     # Python 库入口
│   └── checker.py                      # PlanLean 解析器 + DXF 拓扑提升器 + 10 策略证明引擎 + PNG 渲染器
├── rules/
│   └── default_arch_rules.planlean     # 默认建筑平面形式化规则库（10 条核心定理）
├── docs/
│   ├── planlean-formal-spec.md         # PlanLean 语言文法、领域类型本体与学术生态对照
│   ├── design-rationale-and-retrospective.md  # 多轮体育馆平面实战复盘、根因分析与设计方法论
│   └── images/                         # 基准可视化证明图
├── examples/
│   └── run_benchmark.py                # 独立可复现基准脚本（自动生成 DXF 并运行 PlanLean 证明）
└── skill/
    └── architectural-plan-generation/  # 开箱即用的 AI Agent 建筑平面生成规范 Skill v2.0
        ├── SKILL.md                    # 五阶段出图与 PlanLean 必跑核查门禁流程
        ├── assets/                     # default_arch_rules.planlean + plan-manifest.json
        ├── references/                 # 提取装配规范、CAD 出图核验、PlanLean 规范、实战复盘
        └── scripts/planlean_checker.py # Skill 内置核查脚本
```

---

## 快速上手（Quick Start）

### 1. 安装依赖

需要 Python 3.10+：

```bash
pip install -r requirements.txt
```

### 2. 运行内置双层建筑基准测试

```bash
python -B examples/run_benchmark.py
```

脚本会在 `examples/benchmark_out/` 下生成洁净基线与故障注入两套 DXF、JSON 证明证书（`planlean_proof.json`）、Markdown 证明报告（`planlean_report.md`）与可视化反例标注图（`planlean_overlay_*.png`）。

### 3. 核查你自己的多楼层 DXF 平面图

```bash
python -B planlean/checker.py \
  --spec rules/default_arch_rules.planlean \
  --levels F1=path/to/01_F1.dxf F2=path/to/02_F2.dxf F3=path/to/03_F3.dxf \
  --out-dir ./planlean_out \
  --render-overlays
```

若项目中存在刻意设计的景墙、挡墙或特殊构造节点，可在复制出的项目 `.planlean` 文件中补充 `waiver`：

```lean
waiver PlazaFeatureWall : SpecialConstruct at (10.0, -50.0, 25.0, -40.0) on F1
  reason "入口广场独立导视景墙"
```

---

## 作为 AI Agent Skill 使用（Architectural Plan Generation v2.0）

[`skill/architectural-plan-generation/`](skill/architectural-plan-generation/) 目录是一个完整的、可直接导入 **Antigravity / Codex / Claude Code** 等 Agent 系统的建筑平面生成技能包（v2.0），包含：

1. **默认极简制图约定**：无冗余图例/图框/轴线与杂色填充，保留纯净建筑线权层次；
2. **提取阶段 5 条防返工硬防线**：`0.1 mm` 网格切片量化防漏填、多顶面 Brep 全收与共面楼板/上空虚线布尔合并、开放道路曲线禁封口、语义分层防子串误删墙体；
3. **装配阶段 6 条高频硬约束**：天正首层单剖断禁多余第二跑/尾线、楼梯平台顺直延伸包容室内门洞、跨层看台/坡道 Z 形剖断线与栏杆避让、电梯井与角塔硬裁零穿模、双线窗标准化、湿区与同功能跨层垂直对位；
4. **PlanLean 形式化核查必跑门禁**：在 DWG/PDF 批量出版前强制执行拓扑与墙体定理证明，所有 `ERROR` 级反例达到 `QED` 或登记可追溯 `waiver` 后方可放行。

---

## 文档导航（Documentation）

- [PlanLean 形式化语言与证明策略规范](docs/planlean-formal-spec.md)
- [多轮实战复盘、共性根因与架构设计说明](docs/design-rationale-and-retrospective.md)
- [建筑平面生成 Skill v2.0 主流程文档](skill/architectural-plan-generation/SKILL.md)
- [模型提取与二维装配工程细则](skill/architectural-plan-generation/references/extraction-and-assembly.md)
- [可编辑 CAD 与定比例矢量 PDF 出版核验](skill/architectural-plan-generation/references/cad-and-plotting.md)

## License

[MIT License](LICENSE)
