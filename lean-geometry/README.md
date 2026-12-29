# Geometry of the compatibility body

This directory contains a separate Lean 4 proof of Theorem 1.3 in *Spectral rigidity and joint measurability of k-fold unbiased measurements*, Version 2.0, 22 December 2026. The complete conjunction is `Lift96.geometry` in [Geometry.lean](LiftProof/Geometry.lean). Its only hypotheses are the lower bounds 2 on the degree n and the number k of coordinates.

## Statement and conventions

* Coordinates are indexed by `Fin k` starting at zero. The weights are arbitrary real vectors. `rootPoly` applies the differential operators successively to the monomial of degree n. The operators commute by `act_comm`. Theorems `roots_by_index` and `exact_support` give a real root list and the common maximum of the roots and the linear scores on the body.
* `K` uses the supporting inequalities of the paper. `Feasible` in [LiftMain.lean](LiftProof/LiftMain.lean) specifies affine scalar constraints and a family of real positive semidefinite matrices. In mathlib, positive semidefiniteness includes self-adjointness. The block index type has cardinality k + 2(k−1)(n−1). The projection equality is `lift_iff`.
* `sectionSet` fixes zeros and `remaining` puts the complementary coordinates in a chosen order. `body_reindex` gives invariance under a change of order. The proof of `suppression` bounds the largest root directly using a finite penalty at each test point above the largest critical value.
* A face is a convex extreme subset in the sense of mathlib. `dimA` is the dimension of the direction of its affine span. `positive_faces`, `extreme_geometry` and `exists_nonexposed` give the face and extreme point classifications.
* `DirectSpectra` uses one symmetric affine matrix pencil in the original coordinates, of arbitrary finite size. `direct_two` constructs an arrow matrix. `direct_exposed` proves the obstruction directly by summing the diagonal entries in kernel directions, including at singular feasible matrices. The conclusion is `direct_iff_two`.

The file `RowDet.lean` is shared with the earlier verification of this paper. It is included so this proof builds independently. The verification scope here is Theorem 1.3. The other theorems and the estimates later in the paper have separate scopes.

## Lean 4.37.1

40 source files compiled with 0 warnings. The [record](verification-4.37.1.json) gives the source hashes, build order, warning counts and dependency revisions. The [toolchain](lean-toolchain) and [Lake configuration](lakefile.toml) fix Lean and [mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf).

This directory covers Theorem 1.3. Build the [other development](../lean/README.md) separately for Theorems 1.1 and 1.2.

The following 5 declarations now depend on `Classical.choice`.

* `Lift96.leftIx`
* `Lift96.rightIx`
* `Unbiased.raise_one`
* `Unbiased.raised`
* `Unbiased.raised_empty`

322 previously checked axiom sets are unchanged.

The direct build used the default warning policy. The logs were checked separately for warnings. The earlier scripts and verification records refer to Lean 4.19.0. The current run used direct compilation and separate axiom checks.

From this directory, with Elan, Git and Python 3.11 or later installed, run

```sh
lake update
lake exe cache get
python verify-4.37.1.py
```

The [rebuild script](verify-4.37.1.py) checks the pinned revisions and source hashes, compiles the files in a fresh directory and compares the axiom reports by name. Use `python verify-4.37.1.py --inputs-only` for a source and configuration check without compilation. For the original commands and evidence, check out the [Lean 4.19.0 snapshot](https://github.com/GhoulRabbit/unbiased-measurement-spectra/tree/9133ff24fff0383f2fb535ce5e1822e47d0b1c93).
