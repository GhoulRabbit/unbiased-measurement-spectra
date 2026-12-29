# Lean proofs for the measurement theorems

The entry point [Unbiased.lean](Unbiased.lean) imports [Rigidity](Unbiased/Rigidity.lean) and [EqualSetting](Unbiased/EqualSetting.lean). The [rebuild report](verification-4.37.1.json) covers 62 proof modules plus this import, with per-file SHA-256 values and an axiom audit of 318 theorems and lemmas and 95 definitions and abbreviations.

## Conventions

In the namespace `Unbiased.Measurements`, I is the finite type of k settings, L the finite type of n labels and D a nonempty finite type of d matrix coordinates. The effects are complex positive semidefinite matrices summing to the identity at each setting. Theorem 1.1 starts at k ≥ 2 and the formal statement also allows n = 1. The compatibility results use k,n ≥ 2. The normalized trace is Tr/d. A state variable T is d times a density matrix, so its normalized trace is one. The coordinate u used by `channel` is the coefficient on the selected projection in Eq. (4).

## Verified measurement theorems

| Paper | Declaration or file | Scope |
|---|---|---|
| Theorem 1.1 | [rigidity](Unbiased/Rigidity.lean) | Algebraic identities, projectivity with a common rank and uniform spectrum, and k scalar even moments are equivalent. Every real weighted characteristic polynomial is determined, for every list of distinct settings. |
| Theorem 1.2, Eq. (5) | [signed_compatibility](Unbiased/Compatibility.lean) | Exact marginals, all real support tests, the expectation vector for any one fixed string and the score vector of some parent are equivalent. The box bounds are conclusions. |
| Theorem 1.2, Eq. (6) | [sharp](Unbiased/Signed.lean) | For every signed direction the projections onto the full top spaces, with a common trace normalization, form a maximizing parent. This includes the zero direction. |
| Arbitrary noise | [arbitrary_noise and compatibility](Unbiased/Compatibility.lean) | Dominating marginals correspond to nonnegative support tests and to exact marginals after the uniform floor. |
| At least one weight positive | [top_rank](Unbiased/TopRank.lean), [exposed_direction](Unbiased/ExposedDirection.lean), [peak_gradient and gradient_parent](Unbiased/Gradient.lean) | The top rank is d/n. There is a unique maximizing vector. The Fréchet derivative is its linear score functional. Other weights may be negative. |
| Designolle–Farkas Eq. (17) | [equation17](Unbiased/EqualSetting.lean) | For each setting and label the sum of the equal-weight top projections over strings carrying that label, divided by n^(k−1), equals the specified channel with coefficient λ(1)/k. |

The formal proof of the moment criterion uses a finite-power argument. The logarithmic expansion and the quantitative estimates of Propositions 3.1 and 3.2 are separate arguments in the paper. The separate [geometry library](../lean-geometry/README.md) proves Theorem 1.3, including the semidefinite lift, the faces and the criterion for a direct matrix inequality. Proposition 7.1 and the quaternionic example are treated in the paper. The examples have separate executable checks. No theorem here establishes existence of unbiased tuples at every k,n.

## Lean 4.37.1

63 source files compiled with 0 warnings. The [record](verification-4.37.1.json) gives the source hashes, build order, warning counts and dependency revisions. The [toolchain](lean-toolchain) and [Lake configuration](lakefile.toml) fix Lean and [mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf).

This directory covers Theorems 1.1 and 1.2. The proof of Theorem 1.3 has its [own build](../lean-geometry/README.md).

The following 3 declarations now depend on `Classical.choice`.

* `Unbiased.raise_one`
* `Unbiased.raised`
* `Unbiased.raised_empty`

410 previously checked axiom sets are unchanged.

The direct build used the default warning policy. The logs were checked separately for warnings. The earlier scripts and verification records refer to Lean 4.19.0. The current run used direct compilation and separate axiom checks.

From this directory, with Elan, Git and Python 3.11 or later installed, run

```sh
lake update
lake exe cache get
python verify-4.37.1.py
```

The [rebuild script](verify-4.37.1.py) checks the pinned revisions and source hashes, compiles the files in a fresh directory and compares the axiom reports by name. Use `python verify-4.37.1.py --inputs-only` for a source and configuration check without compilation. For the original commands and evidence, check out the [Lean 4.19.0 snapshot](https://github.com/GhoulRabbit/unbiased-measurement-spectra/tree/9133ff24fff0383f2fb535ce5e1822e47d0b1c93).
