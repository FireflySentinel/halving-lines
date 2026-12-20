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

## 交回前核查

**心跳。** 删除了全部 10 处局部 `maxHeartbeats` 设置，原上限为 100 万至 400 万。以 Lean 4.35.0-rc4 默认每条命令 20 万心跳复编上一版，仅删设置时，6 个文件通过，4 个文件超限。对超限的 `SlopeTree`、`Core/Lemma4_1Proof`、`Chains/Lemma6_2Batch` 和 `Prop3_8/Contradiction`，改用直接不等式和只列相关前提的算术证明。引理 4.1 的势函数估计和小质量边估计另拆为两个私有定理，均由 `core` 调用。原定理的声明保持不变。整库已在默认上限下重新构建。

**警告。** 移除 64 个文件中关闭 `linter.unusedVariables` 的 50 处设置和关闭 `linter.unusedSectionVars` 的 64 处设置。修正类型类作用域，删除无用前提、实参和 `EvStmt`、`ev_holds` 等声明。源码、Lake 配置和工作流均未屏蔽警告，也未调高或取消心跳上限。184 个 Lean 文件均采用新版模块写法，无 `set_option`、Lean 注释、`sorry`、`admit`、自设公理或 `native_decide`。

**题面。** `Challenge.lean` 独立写出 24 条题面，并用 `Halving.Proof` 中的实际证明逐条证明。`Halving.lean` 从这些证明导出原有的 24 个公开名称，`Solution.lean` 导入 `Halving`。题面和解答共用证明库，解答不导入题面。原题面中的 34 个定义逐个用 `rfl` 核对，另有 6 项直接检查根区间、终端取点、沿链传递、双指标记录、细分参数和 H 的平均。

**死代码。** 从 comparator 的 24 个目标出发，沿 Lean 编译后声明的类型和证明体递归检查依赖。182 个 Halving 模块均已导入，扫描到的 3,310 条手写声明全部可达，包括新拆出的两条私有定理。

## 验证

在 Azure 上移开旧的项目构建产物，逐字节核对云端与本地的 188 个源码和配置文件。工作流只对证明库启用 `--wfail`，题面单独普通构建。以下三条命令均通过，零警告。

| 构建范围 | 命令 | Lake 任务数 |
| --- | --- | --- |
| 证明库与解答 | `lake build Halving Solution --wfail` | 9,204 |
| 题面 | `lake build Challenge` | 9,202 |
| 整个工程 | `lake build` | 9,206 |

分别导入 `Halving` 与 `Challenge`，对 24 个目标逐条执行 `#print axioms`，两边输出逐字节一致，每一条都恰好是 `[propext, Classical.choice, Quot.sound]`。

2026 年 12 月 19 日 22:53 CST，`lake comparator --config comparator.json` 在 Linux 沙箱中使用 Lean 默认内核检查全部 24 个目标，退出码为 0，返回 `Lean default kernel accepts the solution` 和 `Your solution is okay!`。`definition_names` 为空，定义另由题面的等式核对。未运行外部内核。

另在独立目录中取出 `30da555` 的原题面，只在命题 3.6、3.7 及联合声明中补入上述 q 量词。其 24 条命题文本与本版逐条一致。该对照题面保留原有定义和 24 个 `sorry` 占位，普通构建报告 24 条警告。使用与本版逐字节相同的证明库、解答和 comparator 配置，这组对照于 22:52 CST 通过全部 24 个目标。对照题面未写入本次提交。

本轮直接提交本地 `main`，未推送 GitHub。远端旧版本由主会话核对后统一处理。
