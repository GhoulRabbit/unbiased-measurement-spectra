# Geometry of the compatibility body

This directory contains a separate Lean 4 proof of Theorem 1.3 in *Spectral rigidity and joint measurability of k-fold unbiased measurements*, Version 2.0, 22 December 2026. The complete conjunction is `Lift96.geometry` in [Geometry.lean](LiftProof/Geometry.lean). Its only hypotheses are the lower bounds 2 on the degree n and the number k of coordinates.

## Statement and conventions

* Coordinates are indexed by `Fin k` starting at zero. The weights are arbitrary real vectors. `rootPoly` applies the differential operators successively to the monomial of degree n. The operators commute by `act_comm`. Theorems `roots_by_index` and `exact_support` give a real root list and the common maximum of the roots and the linear scores on the body.
* `K` uses the supporting inequalities of the paper. `Feasible` in [LiftMain.lean](LiftProof/LiftMain.lean) specifies affine scalar constraints and a family of real positive semidefinite matrices. In mathlib, positive semidefiniteness includes self-adjointness. The block index type has cardinality k + 2(k−1)(n−1). The projection equality is `lift_iff`.
* `sectionSet` fixes zeros and `remaining` puts the complementary coordinates in a chosen order. `body_reindex` gives invariance under a change of order. The proof of `suppression` bounds the largest root directly using a finite penalty at each test point above the largest critical value.
* A face is a convex extreme subset in the sense of mathlib. `dimA` is the dimension of the direction of its affine span. `positive_faces`, `extreme_geometry` and `exists_nonexposed` give the face and extreme point classifications.
* `DirectSpectra` uses one symmetric affine matrix pencil in the original coordinates, of arbitrary finite size. `direct_two` constructs an arrow matrix. `direct_exposed` proves the obstruction directly by summing the diagonal entries in kernel directions, including at singular feasible matrices. The conclusion is `direct_iff_two`.

The file `RowDet.lean` is shared with the earlier verification of this paper. It is included so this proof builds independently. The verification scope here is Theorem 1.3. The other theorems and the estimates later in the paper have separate scopes.

## Reproduction

Use the pinned Lean release, git, Lake, and Python 3.10 or later. In the directory containing this file, run

```
lake update
lake exe cache get
lake env python verify.py --jobs 2
```

The verifier builds the local sources in an empty object directory with warnings treated as errors, checks the required theorem names and inspects the axioms of each named result and definition. It accepts only the standard axioms of propositional extensionality, classical choice, and quotient soundness. The included `verification.txt` records the toolchain, per-source SHA-256 digests and individual dependencies. With a prebuilt mathlib at the pinned commit, the same verifier accepts `--lean` and a `LEAN_PATH` pointing to the dependency objects.
