# 重建 Elizalde 猜想 6.2 的题库单文件

克隆本仓库后，在仓库根目录用 Python 3.9 或更高版本运行下列命令。所需的 Lean 源码、算子数据和归约均已收录，打包只使用 Python 标准库。

```sh
python submission/rebuild.py
```

脚本遍历 95 个模块，将结果与题库单文件逐字节比较，并用收据核对文件大小、SHA-256 和原始裁定。预期大小为 **504,374 字节**，SHA-256 为 `4b97052a194599f1c6cf3d59c09c3ba20bb9b47d27d543d75082829593d3e3f8`。要另存重建结果，可传入 `--output build/proofs/arxiv-2002.12874.lean`。[重建脚本](rebuild.py) · [核验过的单文件](proofs/arxiv-2002.12874.lean) · [核验收据](receipt.json)

## 源码和归约

打包器从 `ElizaldeSolution` 的导入关系开始查找源码。两个同名的紧凑版模块优先于 `proof/` 中的研究版，接入在 Lean 中验证的椭圆证书。两版使用同一份五阶算子数据。[打包器](../proof/bundle_proof.py) · [证明入口](../proof/ElizaldeSolution.lean) · [紧凑版积分](compact-overlay/EllipticIntegral.lean) · [紧凑版换元](compact-overlay/EllipticPullback.lean) · [椭圆证书入口](../proof/PackedEllipticPhysical.lean)

候选算子和临界增长排除引理来自 Romechenko 的归约。仓库保留归约源文件的完整字节，Git blob 为 `68abbda1050206ad56acd09b23c6fe162e192264`。打包时依据 Lean 环境中导出的依赖表保留最终定理使用的声明。[归约原文件](upstream/RomechenkoR1.lean) · [上游 PR #157354](https://github.com/lefttosolve2/open-math-agents/pull/157354) · [依赖表](reduction-dependencies.tsv) · [依赖表导出程序](../proof/proof_dependencies.lean)

## 复查 Lean 裁定

原始裁定由 Linux 上的官方 `tools/check.sh` 生成。检查器对原题 `OMA.S_arxiv_2002_12874.main` 的完整类型核验 `OMA.solution`。Lean 版本为 4.33.1，公理为 `propext`、`Classical.choice` 和 `Quot.sound`。核验用了 176.33 秒，峰值常驻内存为 6,993,196 KiB。[原始裁定与日志](verdict.json) · [检查器、题面及依赖版本](receipt.json) · [核验摘要](verification.json)

要重跑 Lean，请使用收据中的 Left to Solve 检查器提交和 formal-conjectures 提交，将重建文件放入题库仓库的 `proofs/arxiv-2002.12874.lean`，从该仓库的根目录运行下列命令。[固定版本的题库检查器](https://github.com/lefttosolve2/open-math-agents/tree/f87f3992330a1139b9ed3b6cf54edef9e1939485/tools)

```sh
tools/oma.sh check arxiv-2002.12874
```
