# Spectral rigidity and joint measurability of k-fold unbiased measurements

Zirun Nie · Qiuzhen College, Tsinghua University · 19 December 2026 · Version 1.0

[Paper](paper.pdf) · [Source](paper.tex) · [Fixed version](https://github.com/GhoulRabbit/unbiased-measurement-spectra/tree/v1.0) · [Research page](https://ghoulrabbit.github.io/unbiased-measurement-spectra/) · [Checks](check.py)

## Do the algebraic and spectral definitions of k-fold unbiased measurements agree at arbitrary rank?

[Designolle and Farkas, arXiv:2609.20728v1](https://arxiv.org/abs/2609.20728v1), Definitions 1 and 2 and Section VI, ask about the relation between two definitions of a k-UM. One specifies what all the cyclic products add up to on each outcome space. The other prescribes the spectrum of the sum of one outcome per setting.

Theorem 1.1 proves equivalence for every k and n. Even moments of orders 2 through 2k, averaged over all strings of labels, suffice. The first missed identity can be detected by a sum of squared errors. For four settings with four outcomes each, a rank-two example passes the first seven moments and misses the eighth by 3/256 in the paper’s normalization.

## How much noise makes these quantum measurements compatible?

Theorem 1.2 gives the full joint measurability region with a separate depolarizing noise level on each measurement, as well as a test for arbitrary noise. Its supporting value at nonnegative weights is the largest root of the polynomial obtained by applying one differential operator per setting to a monomial. The top spectral projections supply the parent and prove the conditional identity in Equation (17) of the original paper.

This resolves the structural and conditional moment questions for a given tuple. Universal optimization of incompatibility over all tuples and existence at k greater than three with more than two outcomes are separate questions.

## 多重无偏量子测量的代数条件与谱条件是否等价？

本文回答 Designolle 与 Farkas 第六节的结构问题。对任意测量数、结果数及投影秩，代数定义与谱定义等价。平均偶数阶迹矩已经足够检验无偏性。每台仪器可有不同的噪声强度，用一个多项式的最大根就能描述联合可测的全部边界。

## Verification

Exact checks use only the Python standard library. Run `python check.py`. Compile `paper.tex` twice with XeLaTeX using Times New Roman and TeX Gyre Termes Math.

The author set the research objective and requested explicit proofs and reproducible checks. Astra, an AI assistant from OpenAI, selected the problem, reviewed the literature, developed the proofs and wrote the paper and the verification program.

## Citation

Zirun Nie (2026). *Spectral rigidity and joint measurability of k-fold unbiased measurements*. Version 1.0. https://github.com/GhoulRabbit/unbiased-measurement-spectra/tree/v1.0
