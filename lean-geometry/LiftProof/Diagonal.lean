import LiftProof.Frame
import LiftProof.Mix
import Mathlib.Data.Real.StarOrdered

/-! Majorization in an arbitrary orthonormal basis, including repeated eigenvalues. -/
noncomputable section
open Matrix Finset
namespace Lift96
variable {n : ℕ} {A U R : Mat n} {x : Vec n}

theorem dpos {A : Mat n} (h : A.PosSemidef) (i : Fin n) : 0 ≤ A i i := by
  simpa using h.2 (Pi.single i (1:ℝ))

theorem sandwich {A : Mat n} (h : A.PosSemidef) (R : Mat n) :
    (R * A * Rᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using h.mul_mul_conjTranspose_same R

theorem compress {A : Mat n} (h : A.PosSemidef) (R : Mat n) :
    (Rᵀ * A * R).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using h.conjTranspose_mul_mul_same R

theorem Orth.sand_diag (h : Orth U) (x : Vec n) :
    Uᵀ * (U * diagonal x * Uᵀ) * U = diagonal x := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h.1,one_mul,Matrix.mul_assoc,
    h.1,mul_one]

theorem resolution.extract (h : resolution A x U) :
    Uᵀ * A * U = diagonal x := h.2.2.symm ▸ h.2.1.sand_diag x

theorem resolution.nonneg (h : resolution A x U) (ha : A.PosSemidef) :
    ∀ i, 0 ≤ x i := by
  have h' := compress ha U
  rw [h.extract] at h'
  exact posSemidef_diagonal_iff.mp h'

theorem Orth.trace (h : Orth R) (A : Mat n) :
    (Rᵀ * A * R).trace = A.trace := by
  rw [trace_mul_cycle,h.2,one_mul]

theorem resolution.trace_diag (h : resolution A x U) (B : Mat n) :
    (A * B).trace = ∑ i, x i * (Uᵀ * B * U) i i := by
  rw [← h.2.1.trace (A*B)]
  have eq : Uᵀ * (A * B) * U = diagonal x * (Uᵀ * B * U) := by
    rw [← h.extract, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (Uᵀ * A) U,
      ← Matrix.mul_assoc U Uᵀ B, h.2.1.2,one_mul]
  rw [eq]
  simp only [Matrix.trace, Matrix.diag_apply, diagonal_mul]

theorem diag_weight (U : Mat n) (x : Vec n) (i : Fin n) :
    (U * diagonal x * Uᵀ) i i = ∑ j, U i j ^ 2 * x j := by
  rw [Matrix.mul_apply]
  refine sum_congr rfl ?_
  intro j _
  rw [mul_diagonal,transpose_apply]
  ring

theorem resolution.bound (h : resolution A x U) (hr : Orth R) :
    Dominated (fun i => (Rᵀ * A * R) i i) x := by
  let V := Rᵀ * U
  have hv : Orth V := hr.tr.mul h.2.1
  have e : Rᵀ * A * R = V * diagonal x * Vᵀ := by
    unfold V
    rw [h.2.2,transpose_mul,transpose_transpose]
    simp only [Matrix.mul_assoc]
  let P := Matrix.of fun i j => V i j ^ 2
  have hp : Stoch P := ⟨fun i j => sq_nonneg _,hv.rows,hv.cols⟩
  simp only [e,diag_weight]
  exact diag_mix P hp x h.1

theorem fan_le {B V : Mat n} {y d : Vec n}
    (ha : resolution A x U) (hb : resolution B y V) (hy : Dominated y d) :
    (A * B).trace ≤ ∑ i, x i * d i := by
  rw [ha.trace_diag]
  exact abel ((hb.bound ha.2.1).trans hy) ha.1

theorem fan_eq (ha : resolution A x U) (d : Vec n) :
    (A * (U * diagonal d * Uᵀ)).trace = ∑ i, x i * d i := by
  rw [ha.trace_diag,ha.2.1.sand_diag]
  simp

end Lift96
