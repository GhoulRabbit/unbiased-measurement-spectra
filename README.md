# Spectral rigidity and joint measurability of k-fold unbiased measurements

Zirun Nie · Qiuzhen College, Tsinghua University · Version 2.0 · Revised 24 December 2026

[Paper](paper.pdf) · [Source](paper.tex) · [Theorems 1.1 and 1.2](lean/README.md) · [Theorem 1.3](lean-geometry/README.md) · [Manuscript page](https://ghoulrabbit.github.io/unbiased-measurement-spectra/) · [Version 2.0](https://github.com/GhoulRabbit/unbiased-measurement-spectra/tree/v2.0) · [Original version](https://github.com/GhoulRabbit/unbiased-measurement-spectra/tree/v1.0)

**Lean 4.37.1.** [`lean-v4.37.1`](https://github.com/GhoulRabbit/unbiased-measurement-spectra/tree/lean-v4.37.1) fixes the proof files and toolchain for this check. See [algebra and spectra](lean/README.md) and [geometry](lean-geometry/README.md) and the [Lean 4.19.0 snapshot](https://github.com/GhoulRabbit/unbiased-measurement-spectra/tree/9133ff24fff0383f2fb535ce5e1822e47d0b1c93). The manuscript remains at version 2.0. Its statements and the scope of the formalization are unchanged. Historical checksums and version-specific scripts apply to the original snapshot.

## Algebraic and spectral criteria for k-fold unbiasedness

Do algebraic and spectral k-fold unbiased measurements agree at arbitrary rank?

[Designolle and Farkas, Definitions 1 and 2 and Section VI](https://arxiv.org/abs/2609.20728v1) ask whether cyclic identities and prescribed selected-sum spectra characterize the same tuples. Theorem 1.1 proves equivalence for every number of settings k ≥ 2 and outcomes n ≥ 2, starting from arbitrary finite-dimensional positive operator-valued measurements. Equality of the k averaged even trace moments up to order 2k suffices. Every selected sum then has a prescribed characteristic polynomial for all real weights.

Proposition 3.1 determines the first missed moment for projective tuples as an exact sum of squared compression errors. A rank-two example with four settings and four outcomes agrees through degree seven and misses the eighth moment by 3/256.

## Joint measurability under unequal and signed noise

What are the joint measurability thresholds for unequal and signed noise?

Fix a string of outcome projections. The possible vectors of their expectations in a single density matrix give precisely the joint measurement region for the marginals in Eq. (4). Theorem 1.2 also identifies this body with the scores of arbitrary parent measurements. A coordinate u is the probability of reporting the chosen label correctly on its own range. The corresponding depolarizing visibility is (nu − 1)/(n − 1). The signed tests use every real weight vector. Nonnegative tests describe arbitrary noise, equivalently the exact region after raising each coordinate below 1/n to 1/n.

For weights w the support value is the largest zero of the polynomial obtained by applying the commuting operators 1 − (wᵢ/n) d/dt to tⁿ. The normalized top spectral projections give a parent for every direction, including repeated largest roots. Equal weights give the conditional identity in Eq. (17) of the original paper.

## Spectrahedrality of the compatibility region

Is the region a spectrahedron?

Theorem 1.3 applies even when the existence of the measurements is unknown. The region is the image of a chain of real density matrices with spectral majorization constraints. It uses k + 2(k − 1)(n − 1) positive semidefinite blocks of order n and scalar linear constraints. Setting m < n coordinates to zero leaves (n − m)/n times the smaller body with n − m outcomes and k − m settings. This gives all positive-dimensional proper faces. For k ≥ 2 the body has a direct linear matrix inequality in the original variables exactly when n = 2. Proposition 7.1 gives a quantitative coordinate bound at a simple largest root.

The problem for one unbiased tuple is distinct from the universal selected-sum lower bound over all projective tuples. Existence for all parameters is not assumed.

## 多重无偏测量的代数条件与谱条件

多重无偏测量的代数条件和谱条件是否等价？

Designolle 与 Farkas 在第六节提出，多重无偏测量的代数条件和谱条件在任意秩下是否等价？两者等价。每台仪器各取一个结果，把这些效应矩阵相加。对所有选法取平均，只须检查第 2、4、…、2k 阶迹矩。对投影测量，第一次偏离的大小可精确写成一组平方和。

不同测量加上不同强度的噪声，何时存在一次联合测量？只要固定每台仪器的一个结果，让同一个量子态在这些投影上取期望，就能得到整个相容区域。每个测量可有负的去极化参数。即使尚未知相应的测量是否存在，标量多项式定义的区域也有一个小型半正定表示。至少两台仪器、每台至少三个结果时，任何这样的表示都需要辅助变量。

## Reproduction and scope

- Compile [paper.tex](paper.tex) three times with XeLaTeX, Times New Roman and TeX Gyre Termes Math.
- Run `python check.py` for the integer quaternion calculations, signed examples and exact moment errors. This uses the Python standard library.
- Run `python check_geometry.py` for the matrix recursion, majorization witnesses, projected pencils, loss bounds and exact finite differences in the large-penalty limit. The floating-point checks are numerical tests. The runs here used Python 3.12.14 and NumPy 2.3.5. [Run output](checks.txt) and [Original checksums](https://github.com/GhoulRabbit/unbiased-measurement-spectra/blob/9133ff24fff0383f2fb535ce5e1822e47d0b1c93/SHA256SUMS) are included.
- The [measurement proofs](lean/README.md) cover Theorems 1.1 and 1.2 and Eq. (17) of Designolle and Farkas. The [geometry proof](lean-geometry/README.md) establishes Theorem 1.3 for all n, k ≥ 2. Its final declaration is [Lift96.geometry](lean-geometry/LiftProof/Geometry.lean). See the [measurement audit](lean/verification-4.37.1.json) and the [geometry audit](lean-geometry/verification-4.37.1.json). Propositions 3.1, 3.2 and 7.1 have separate proofs in the paper.

## Version history

The revision of 24 December 2026 identifies the scope of the Lean proofs in the section on formal verification and links to the [proofs and verification scripts](https://github.com/GhoulRabbit/unbiased-measurement-spectra/archive/6e020cc25bbd16579bfb73ab5db38163a3681c91.zip) in the Acknowledgment. The mathematical statements and proofs are unchanged.

The Lean supplement of 23 December 2026 adds a proof of Theorem 1.3 to the two proofs accompanying Version 2.0. Both proof directories build independently. They share the determinant identity in RowDet.lean. The versioned manuscript and archives are unchanged.

[Version 1.0](https://github.com/GhoulRabbit/unbiased-measurement-spectra/tree/v1.0) appeared on 19 December 2026 with the equivalence, moment test, defect identity and nonnegative noise analysis. [Version 2.0](https://github.com/GhoulRabbit/unbiased-measurement-spectra/tree/v2.0) adds signed compatibility, the realization by one string, the geometric results, the formal proofs and an updated comparison with related work. [Download the versioned archive](https://github.com/GhoulRabbit/unbiased-measurement-spectra/archive/refs/tags/v2.0.zip).

I set the research goals and asked for full proofs and reproducible checks. I wrote part of the abstract and the closing text. Astra, an AI assistant from OpenAI, identified the questions, developed the arguments and wrote the manuscript and tests. For this revision Astra (GPT-6.3 Astra) derived the signed region and its geometry and wrote the Lean proofs.

## Citation

Zirun Nie (2026). Spectral rigidity and joint measurability of k-fold unbiased measurements. Version 2.0, 22 December 2026. https://github.com/GhoulRabbit/unbiased-measurement-spectra/tree/v2.0
