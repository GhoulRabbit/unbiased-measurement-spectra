import LiftProof.Chain
import Mathlib.Analysis.Matrix.Order
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.LocallyConvex.Separation
/-! Compactness of real density matrices via Gram factors. -/
noncomputable section
open Matrix Finset
namespace Lift96
variable {n k : ℕ}

def gram (M : Mat n) : Mat n := Mᵀ * M

theorem gram_trace (M : Mat n) :
    (gram M).trace = ∑ j, ∑ i, M i j ^ 2 := by
  simp only [gram,Matrix.trace,diag_apply,Matrix.mul_apply,Matrix.transpose_apply,pow_two]

theorem gram_control {M : Mat n} (hm : (gram M).trace = 1) (i j : Fin n) :
    ‖M i j‖ ≤ 1 := by
  rw [gram_trace] at hm
  have h := (single_le_sum (f := fun l => M l j ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ i)).trans
    (single_le_sum (f := fun r => ∑ l, M l r ^ 2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ j))
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> nlinarith

theorem gram_cont : Continuous (gram : Mat n → Mat n) :=
  continuous_id.matrix_transpose.matrix_mul continuous_id

open scoped MatrixOrder Matrix.Norms.Operator in
theorem compact_dens (n : ℕ) : IsCompact {X : Mat n | Density X} := by
  have e : {X : Mat n | Density X} =
      gram '' {M : Mat n | (gram M).trace = 1} := by
    ext X
    constructor
    · intro h
      obtain ⟨M,hm⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
        (show X.PosSemidef from h.1).nonneg
      have he : X = gram M := by
        simpa only [gram,star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] using hm
      exact ⟨M,show (gram M).trace = 1 by rw [← he]; exact h.2,he.symm⟩
    · rintro ⟨M,hm,rfl⟩
      exact ⟨by simpa only [gram,conjTranspose_eq_transpose_of_trivial]
                  using Matrix.posSemidef_conjTranspose_mul_self M,hm⟩
  rw [e]
  apply IsCompact.image _ gram_cont
  let K := Metric.closedBall (0:ℝ) 1
  have hk : IsCompact K := isCompact_closedBall _ _
  let B : Set (Mat n) :=
    Set.univ.pi (fun _ : Fin n => Set.univ.pi (fun _ : Fin n => K))
  have hb : IsCompact B := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => hk
  apply hb.of_isClosed_subset
  · exact isClosed_eq gram_cont.matrix_trace continuous_const
  · intro M hm i _ j _
    exact Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact gram_control hm i j)

theorem rotate_test {X : Mat n} {d : Vec n} :
    (∃ x V, resolution X x V ∧ Dominated x d) ↔ X.IsHermitian ∧
      X.trace = ∑ i, d i ∧
      ∀ R : Mat n, Orth R → ∀ t, initial (Rᵀ * X * R).diag t ≤ initial d t := by
  constructor
  · rintro ⟨x,V,hx,hd⟩
    refine ⟨?_,(trace_res hx).trans hd.1,fun R hr t => ((hx.bound hr).trans hd).2 t⟩
    rw [hx.2.2,IsHermitian,conjTranspose_eq_transpose_of_trivial]
    have sta : (diagonal x)ᵀ = diagonal x := by
      ext i j
      by_cases e : i = j <;> simp [e,Ne.symm]
    simp only [transpose_mul,sta,transpose_transpose,Matrix.mul_assoc]
  rintro ⟨hx,he,h⟩
  obtain ⟨x,V,hr⟩ := exists_res hx
  refine ⟨x,V,hr,(trace_res hr).symm.trans he,?_⟩
  intro t
  have q := h V hr.2.1 t
  simpa only [hr.extract,diag_diagonal] using q

end Lift96
