# Surányi 矩阵迹不等式的二维反例

Surányi's matrix trace inequality fails for real symmetric positive semidefinite matrices of size 2 × 2 for every $m\ge7$. The explicit seven-matrix example has an exact left-minus-right value of $-255750/629$. Both results have been checked in Lean 4.

## 论文与形式化证明

- [中文论文 PDF](paper/Suranyi-matrix-trace-counterexamples.pdf)
- [可编辑 Word 版](paper/Suranyi-matrix-trace-counterexamples.docx)
- [Lean 源码](Suranyi.lean) · [独立复核项目 ZIP](downloads/Suranyi-Lean4.zip)

论文用两个秩一投影和一个实对称矩阵构造反例族，并将差值分解为平方项与多项式的乘积。该多项式在原点的取值为 $p(29-6p)/4$，其中 $p=m-2$。整数条目反例和正定扰动见论文第 3.3 节。$m=2$ 时恒取等号，$3\le m\le6$ 的逐阶判定仍待研究。

## 复核

使用 Lean 和 Mathlib v4.24.0。已安装 Elan 和 Git 时，在仓库根目录运行下列命令。

~~~sh
lake exe cache get Mathlib.LinearAlgebra.Matrix.PosDef Mathlib.Tactic Mathlib.Topology.Instances.Real.Lemmas
lake build
~~~

核心声明为 `Suranyi.original_seven`、`Suranyi.conjecture_false`、`Suranyi.real_counterexamples_of_ge_seven` 和 `Suranyi.counterexamples_of_ge_seven`。`#print axioms` 的输出仅含 `propext`、`Classical.choice` 和 `Quot.sound`。

## 来源

- M. Bencze，[About Surányi’s Inequality](https://rgmia.org/papers/v8n2/M4.pdf)，标量原式。
- E. Masoumi，[MathOverflow Conjecture 3](https://mathoverflow.net/a/499436)，本文所反驳的矩阵推广。

论文和 Lean 源码由 OpenAI Codex 生成，核心定理由 Lean 4 核验。
