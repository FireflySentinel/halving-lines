# Halving lines 形式化核对报告

论文为 `paper/halving_lines.tex`。全部 3 条编号定理、5 条编号命题、1 条编号推论均有 Lean 证明。以下名称均在 `Halving` 命名空间，均已列入 `comparator.json`。

| 论文条目 | Lean 声明 |
| --- | --- |
| 猜想 1.1 | `h_littleO` |
| 定理 1.2 | `h_lower`、`h_upper`、`h_exponent` |
| 定理 1.3 | `kSets_upper` |
| 定理 1.3 后的 k 边、k 层结论 | `kEdges_upper`、`kLevel_upper` |
| 定理 1.4 | `packing_theorem` |
| 引理 2.1、2.2 | `paper_lemma2_1`、`paper_lemma2_2` |
| 引理 3.2 | `paper_windows` |
| 命题 3.3 | `paper_segments` |
| 命题 3.6、3.7 | `paper_prop3_6`、`paper_prop3_7`、`paper_horizontal_estimates` |
| 命题 3.8 | `paperExponent_eq_one` |
| 推论 4.3 | `paper_cor4_3` |
| 命题 7.1 | `paper_incidence` |

此外，`PaperA_eq_A`、`PaperPsi_eq_Dfun`、`paperExponent_eq_dExp` 证明论文定义与内部定义相等。`dExp_eq_one`、`switch_near_linear`、`halving_near_linear` 也列入核验，共 24 个目标。

## 细分与量词

- 溢出标签 `Lab.heavy` 记录代表点编号和两条中线各自的距离指标 `farX`、`farY`。两个布尔值分别进入段的历史记录，计数界为 4·2ᴰ。
- `Rectangles.Tree.CtrSpec` 要求代表点所在子节点的质量不小于所有兄弟节点的质量。单点节点只能取该点。`heavyChild` 为每个非终端重节点固定重子节点，`tipCell` 沿固定链到达终端。`cen_step` 证明父节点与其固定重子节点的代表点相等。
- `RootOK` 要求 θ ≤ 0 且 1 < θ + 2，故根区间 [θ, θ+2) 包含 [0,1]。命题 3.3 对任意满足引理 3.2 所列条件的构型族成立，子序列上的模型直接使用输入构型和平移。没有把 `FullSweep` 加为前提。
- 命题 3.6、3.7 和联合声明对任意满足引理 3.2 及命题 3.3 条件的斜率构型族成立。按 `eq:hierarchy` 依次量化 C、A、κ、B、δ、R、q、K、m。A 遍历所有充分大的实数，细分步数为 ⌈log₂ A⌉ + 2。在每个充分大的 R 之后，证明对某个 q₀ > 1/d 及全部 1/d < q ≤ q₀ 成立，K 的门槛可依赖 q。第 7 节使用的辅助量 κₓ 在 C 后对所有充分小的正值成立，不进入细分定义。
- 三个声明使用同一个 `paperSubdivision`。`H_eq_canonical` 证明计算时使用的离散位数和足够长的段数截断不改变 H。上下界从同一个联合估计投影得到。`dExp_eq_one` 由窗口构造、选段和联合估计推出。依赖检查确认这些步骤均未调用 d = 1。
- 命题 7.1 的内部证明现允许深度偏移为零，公开命题沿用论文的 r₀ ≥ 1。已删除原先单独处理 r₀ = 1 的分支。

## 警告、证明与清理

移除了 64 个文件中全部 114 处关闭警告的设置，修正类型类作用域，删除无用前提、传递实参及 `EvStmt`、`ev_holds` 等不用的声明。工作流构建使用 `lake build --wfail`，出现警告即失败。184 个 Lean 文件均采用新版模块写法，无 Lean 注释、警告屏蔽、`sorry`、`admit`、自设公理或 `native_decide`。

`Challenge.lean` 独立写出 24 条题面，并用 `Halving.Proof` 中的实际证明逐条证明。`Halving.lean` 从这些证明导出原有的 24 个公开名称，`Solution.lean` 导入 `Halving`。题面和解答共用证明库，解答不导入题面。原题面中的 34 个定义逐个用 `rfl` 核对，另有 6 项直接检查根区间、终端取点、沿链传递、双指标记录、细分参数和 H 的平均。对最终目标的类型及证明体做传递依赖检查，所有 182 个 Halving 模块均导入，扫描到的 3,308 条手写声明全部可达。

## 验证

Lean 4.35.0-rc4。移开项目旧构建产物后，`lake build --wfail` 与 `lake build` 均通过，共 9,206 个任务，零警告。分别导入 `Halving` 与 `Challenge`，对 24 个目标逐条执行 `#print axioms`，两边输出逐字节一致，每一条都恰好是 `[propext, Classical.choice, Quot.sound]`。

2026 年 12 月 19 日 22:33 CST，`lake comparator --config comparator.json` 在 Linux 沙箱中使用 Lean 默认内核检查全部 24 个目标，退出码为 0，返回 `Lean default kernel accepts the solution` 和 `Your solution is okay!`。`definition_names` 为空。未运行外部内核。

本轮直接提交本地 `main`，未推送 GitHub。远端旧版本由主会话核对后统一处理。
