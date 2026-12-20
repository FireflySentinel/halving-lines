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
- 题面的 `Rectangles.Grid.CtrSpec` 和证明库的 `Rectangles.Tree.CtrSpec` 均要求代表点所在子节点的质量不小于所有兄弟节点的质量。单点节点只能取该点。`heavyChild` 为每个非终端重节点固定重子节点，`tipCell` 沿固定链到达终端。`cen_step` 证明父节点与其固定重子节点的代表点相等。
- `RootOK` 要求 θ ≤ 0 且 1 < θ + 2，故根区间 [θ, θ+2) 包含 [0,1]。命题 3.3 对任意满足引理 3.2 所列条件的构型族成立，子序列上的模型直接使用输入构型和平移。没有把 `FullSweep` 加为前提。
- 命题 3.6、3.7 和联合声明对任意满足引理 3.2 及命题 3.3 条件的斜率构型族成立。按 `eq:hierarchy` 依次量化 C、A、κ、B、δ、R、q、K、m。A 遍历所有充分大的实数，细分步数为 ⌈log₂ A⌉ + 2。在每个充分大的 R 之后，存在 q₀ > 1/d，使界对全部 1/d < q ≤ q₀ 成立，K 的门槛可依赖 q。第 7 节使用的辅助量 κₓ 在 C 后对所有充分小的正值成立，不进入细分定义。
- 三个声明使用同一个 `paperSubdivision`。`H_eq_canonical` 证明计算时使用的离散位数和足够长的段数截断不改变 H。上下界从同一个联合估计投影得到。`dExp_eq_one` 由窗口构造、选段和联合估计推出。依赖检查确认这些步骤均未调用 d = 1。
- 命题 7.1 的内部证明允许深度偏移为零，公开命题沿用论文的 r₀ ≥ 1。已删除原先单独处理 r₀ = 1 的分支。

## 题面与解答

- 正式的 `Challenge.lean` 只导入 `Mathlib` 和 `HalvingDefinitions`。后者只导入 `Mathlib`，只含定义、数据结构和实例。24 个定理的题面各用一个 `sorry` 占位。解答 `Solution.lean` 只导入 `Halving`，证明库不导入题面。
- 相比原独立题面，除导入外，只在命题 3.6、3.7 及联合声明各补了一行 q 的量词。题面单独写出的 34 个定义与证明库的定义逐一用 `rfl` 验证。其余共用定义直接取自同一文件。
- `TreeModel.stop_eq` 证明题面的停止深度就是首次满足停止门槛的深度。`stoppingEntropy_eq` 和 `stoppingConditionalEntropy_eq` 核对两种熵。`grid_walk`、`grid_cen` 证明重子节点链与代表点一致，`subdivision_RecF` 证明所有段的历史一致，`subdivision_information` 和 `subdivision_Hsum` 分别给出逐段水平信息及其总和的等式。`conditionalH_eq`、`H_eq_process` 再证明随机选择取平均后的 H 相等。

## 交回前核查

**心跳**

删除了全部 10 处局部 `maxHeartbeats` 设置，原上限为 100 万至 400 万。Lean 4.35.0-rc4 默认每条命令上限为 20 万。初次去掉设置后，6 个文件通过，4 个文件超限。对超限的 `SlopeTree`、`Core/Lemma4_1Proof`、`Chains/Lemma6_2Batch` 和 `Prop3_8/Contradiction`，改用直接不等式和只列相关前提的算术证明。引理 4.1 的势函数估计和小质量边估计另拆为两个私有定理，均由 `core` 调用。原定理的声明保持不变。整库已在默认上限下重新构建。

**警告**

移除 64 个文件中关闭 `linter.unusedVariables` 的 50 处设置和关闭 `linter.unusedSectionVars` 的 64 处设置。修正类型类作用域，删除无用前提、实参和 `EvStmt`、`ev_holds` 等声明。源码、Lake 配置和工作流均未屏蔽警告，也未调高或取消心跳上限。证明库、共用定义和解答均无 `sorry`、`admit`、自设公理或 `native_decide`。所有 Lean 源文件使用新版模块写法，无注释和 `set_option`。

**死代码**

已合并重复的斜率单元等价证明，删除旧的定理别名和只转发导入的内部文件。只在证明中使用的 8 个定义已移回证明库。以 24 个目标为起点，从 Lean 编译后的声明递归遍历类型和证明体，并按模块及源码位置逐条核对。共检查 178 个证明库及共用定义模块，包括入口 `Halving`。3,383 条手写声明全部可达。题面命题的依赖中没有项目自定义的证明定理。

## 验证

在 Azure 上移开旧项目构建产物后重新编译。云端与本地的 180 个 Lean 文件和 4 个构建、核验配置文件已逐字节核对一致。

| 命令 | 结果 |
| --- | --- |
| `lake build Halving Solution --wfail` | 通过，零警告 |
| `lake build Challenge` | 通过，只有题面的 24 条 `sorry` 警告 |
| `lake build` | 通过，只有上述 24 条题面警告 |
| `#print axioms` | 分别导入 `Halving` 和 `Solution`，24 个解答目标逐条输出一致，均恰为 `[propext, Classical.choice, Quot.sound]` |
| `lake comparator --config comparator.json` | 2026 年 12 月 19 日 23:45 CST 通过，Linux 沙箱中 Lean 默认内核接受全部 24 个目标，退出码为 0 |

comparator 在题面与解答两侧分别导出 24 个目标，返回 `Lean default kernel accepts the solution` 和 `Your solution is okay!`。

另在没有证明库源码、解答和旧项目构建产物的目录中，用 `Challenge.lean`、`HalvingDefinitions.lean` 和构建配置单独编译题面。编译通过，项目只生成了 `Challenge.olean` 和 `HalvingDefinitions.olean`。工作流只对证明库与解答使用 `--wfail`。题面正常编译，未关闭任何警告。

本轮只提交本地 `main`，未向 GitHub 推送或强推。旧版本由主会话核对后统一处理。
