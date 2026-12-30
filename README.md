# Elizalde 猜想 6.2

将一条 Dyck 路径沿中线对折，用 $s$ 标记左右两半重合的步数，用 $z$ 标记半长。Sergi Elizalde 问，这个生成函数 $D(s,z)$ 是否满足一个五阶线性微分方程，同时在 $\mathbb Q(s,z)$ 上非代数。这个公开仓库收录两项结论的完整 Lean 证明。[原论文第 6 节](https://arxiv.org/html/2002.12874#S6) · [Left to Solve 题目](https://lefttosolve.com/p/arxiv-2002.12874)

> **项目难度 · v1　52/120 · 3-medium**　沿用原评，未纳入[本轮 v2 重评](https://github.com/SRestia/ai-for-math-research/blob/main/docs/scoring-v2.md)。

**在 Lean 4.33.1 中，`Elizalde.solution` 已通过原题的完整类型检查。** 证明给出六个多项式 $a_i(s,z)$，其中 $a_5\ne0$、每个 $a_i$ 关于 $z$ 的次数至多为 27，并证明

$$
\sum_{i=0}^5 a_i(s,z)\,\partial_z^iD(s,z)=0.
$$

同一个定理还证明 $D(s,z)$ 不满足任何非零多项式代数关系。最终定理的公理审计只列出 `propext`、`Classical.choice` 和 `Quot.sound`。[最终定理](proof/ElizaldeSolution.lean) · [原题两项结论及次数界](proof/FinalStatement.lean) · [核验记录](proof/lean-check.md)

## 证明从哪里读

1. 将对折后的路径写成两条终点相同的非负步行，用反对称性得到原题生成函数的形式围道积分。[数学推导](proof/period.md) · [积分与原题相等](proof/OfficialPeriod.lean)
2. 将积分分成有理项、两个单根式项和一个椭圆积分。留数计算处理前三项，最后一项在五阶算子作用下成为全导数，积分为零。[完整分解](proof/IntegralCharacters.lean) · [椭圆积分方程](proof/EllipticIntegral.lean) · [回到原生成函数](proof/ConclusionAssembly.lean)
3. 计算一条标记对称边的一阶矩，在临界点得到与代数函数不相容的增长，从而排除代数关系。[一阶矩](proof/first-moment.md) · [非代数性](proof/Nonalgebraic.lean)

Elizalde 在原论文中写明，促成五阶、次数 27 这一猜想的计算来自 Alin Bostan（2019 年 7 月私人通信）。本证明使用的显式算子系数，以及将临界增长转化为非代数性的排除引理，来自 Romechenko 的归约。SRestia 的 AI 辅助研究项目证明了这个算子消去原生成函数，证明了所需的临界增长，并形式化了原题的两项结论。[原论文第 6 节](https://arxiv.org/html/2002.12874#S6) · [Romechenko 的 PR #157354](https://github.com/lefttosolve2/open-math-agents/pull/157354) · [独立公开仓库的初始证明提交](https://github.com/SRestia/elizalde-conjecture-6-2/commit/30719632facdcad45edfaf3306acc50c1a385025)

### 已有结果与优先权

2018 年，Emeric Deutsch 已登记这个统计量的互补三角表；逐行反序得到 Elizalde 的对称步数表。Alois P. Heinz 给出了精确枚举递推。Václav Kotesovec 同年记录的渐近预报已经体现出第一矩的常数 $2/\pi$。本项目给出了该第一矩渐近的严格证明，并用它推出原题的非代数性。[Deutsch 的三角表及 Heinz 的递推](https://oeis.org/A298645/internal) · [第一矩的早期记录](https://oeis.org/A298646/internal) · [Elizalde 的系数表](https://oeis.org/A341445)

恰有一条对称边的路径数也有一条 2018 年的渐近预报。如果这一预报有独立证明，它已足以推出非代数性。至 2026 年 12 月 2 日，我们在核查的原始条目、论文和引用链中，尚未找到该渐近式的公开推导，也未找到此前证明完整双变量猜想的文献。就这些已核查的来源而言，本仓库给出了该猜想两项结论的首个公开记录的完整形式化证明。数学发现的优先权仍待进一步文献证据。[特殊列记录](https://oeis.org/A298647/internal) · [原论文引用索引](https://openalex.org/W3008229461)

## 题库单文件证明


题库所需的单文件共 **504,374 字节**。2026 年 12 月 2 日，Linux 上的官方检查脚本 `tools/check.sh` 用 176.33 秒接受了原题定理 `OMA.solution`。文件 SHA-256 为 `4b97052a194599f1c6cf3d59c09c3ba20bb9b47d27d543d75082829593d3e3f8`。核验时将该文件放在 Left to Solve 仓库中的相同位置，然后运行下列命令。[完整单文件](submission/proofs/arxiv-2002.12874.lean) · [本地官方检查记录](submission/verification.json)

~~~sh
tools/oma.sh check arxiv-2002.12874
~~~

用 Python 标准库可以从本仓库的 95 个模块重建这个文件，并与通过检查的版本逐字节比对。[紧凑版重建说明](submission/REBUILD.md) · [检查器原始裁定](submission/verdict.json) · [核验收据](submission/receipt.json)

## 从源码复算

工具链为 Lean 4.33.1，Mathlib 固定在 `0df444a360eaa60ab8c11dca51a86af692955474`，formal-conjectures 固定在 `9097e2f90e66d2f6244209cb1c07f7120d17ec53`。Python 数据生成器使用 python-flint。先按说明生成并验证椭圆证书，再运行原题检查脚本。在两个阶段使用同一套 Lean 和 Mathlib。[椭圆证书构建命令](proof/README-elliptic.md) · [原题检查命令、上游源文件及其 Git 哈希](proof/lean-check.md)

## English

This repository contains a kernel-checked Lean proof of both parts of Sergi Elizalde's Conjecture 6.2 on the symmetry of Dyck paths. The bivariate generating function is nonalgebraic and satisfies a fifth-order differential equation whose polynomial coefficients have degree at most 27 in the series variable. The upstream checker accepted the single-file proof in a local Linux run. SRestia submitted that proof in PR #184362, which was open on 4 December 2026. [Lean theorem](proof/ElizaldeSolution.lean) · [Reproduction instructions](proof/lean-check.md) · [Upstream submission](https://github.com/lefttosolve2/open-math-agents/pull/184362)

Run `python submission/rebuild.py` to reproduce the exact single-file proof offline. [Compact proof sources and checker receipt](submission/REBUILD.md)

## 本项目中的难度评级

### v1 原始评级与分档

第三、四层仍沿用 v1。本题没有 [v2 评分卡](https://github.com/SRestia/ai-for-math-research/blob/main/catalog/scores-v2.md)。

在我们的项目中，这道题评为 **52/120，第 3-medium 层**。它是尺子的校准点之一。

**评分方法。** 分数评的是题目本身的难度，按题目被解决之前的状态估计，不因后来出现的新工具（包括我们自己的方法）或我们解题的快慢而降低；属主观估计，误差约 ±10。由一个 AI 模型提出分数，另一家厂商的模型质疑并调整。尺子从 1 到 120，分六层，每层 20 分，再按三分位分为 low、medium、high；千禧年难题级在 120。大致每升一层，所需投入增加一个数量级。已解决的名题按其解决之前的难度放置。校准点：Elizalde 猜想 6.2 ≈ 52，Chen–Lin 问题 6.2 ≈ 58。

| 层 | 分数 | 大致投入 | 参照 |
| --- | --- | --- | --- |
| 1 | 1–20 | 课程习题 | — |
| 2 | 21–40 | 竞赛高手几小时到几天 | 奥数难题 |
| 3（low / medium / high） | 41–47 / 48–53 / 54–60 | 强博士生或专家几周到几个月 | 论文末尾的问题；问题栏与 Kourovka 类问题 |
| 4（low / medium / high） | 61–67 / 68–73 / 74–80 | 专家几个月到几年，或大规模计算 | R(4,5) = 25；不存在 10 阶射影平面 |
| 5（low / medium / high） | 81–87 / 88–93 / 94–100 | 开放几十年，顶尖团队突破 | 敏感度猜想；四色定理；素数间隔有界 |
| 6（low / medium / high） | 101–107 / 108–113 / 114–120 | 半个世纪到上百年的中心问题，直至千禧年难题 | Mordell 猜想；费马大定理；庞加莱猜想 |
