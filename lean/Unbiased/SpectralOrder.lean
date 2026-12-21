import Unbiased.Columns

/-! Maximal roots and matrix upper bounds. -/
noncomputable section
namespace Unbiased
open Finset Polynomial
open scoped ComplexOrder
variable {D : Type*} [DecidableEq D] [Fintype D] {A : Mat D}

theorem root_iff (h : A.IsHermitian) (z : ℝ) :
    A.charpoly.IsRoot (z:ℂ) ↔ ∃ j, h.eigenvalues j = z := by
  rw [(same_spectrum h).1,asDiag,diag_polynomial,Polynomial.IsRoot.def,
    eval_prod,prod_eq_zero_iff]
  simp only [mem_univ,true_and,eval_sub,eval_X,eval_C,sub_eq_zero,Complex.ofReal_inj]
  exact exists_congr fun _ => eq_comm

omit [DecidableEq D] in
theorem ps_scale {c : ℝ} (hc : 0 ≤ c) (ha : A.PosSemidef) :
    (c • A).PosSemidef := by
  obtain ⟨Y,hY⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp ha
  have e0 : star (Real.sqrt c • Y) * (Real.sqrt c • Y) = c • A := by
    change A = star Y * Y at hY
    rw [star_smul,star_trivial (Real.sqrt c),smul_mul_assoc,mul_smul_comm,smul_smul,
      Real.mul_self_sqrt hc,← hY]
  rw [← e0]
  exact Matrix.posSemidef_conjTranspose_mul_self _

omit [DecidableEq D] in
theorem ps_sum {J : Type*} (T : Finset J) (F : J → Mat D)
    (h : ∀ j ∈ T, (F j).PosSemidef) : (∑ j ∈ T, F j).PosSemidef := by
  classical
  induction T using Finset.induction_on with
  | empty => rw [sum_empty]; exact Matrix.PosSemidef.zero
  | @insert a S ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h _ (mem_insert_of_mem hi))

theorem spec_upper (h : A.IsHermitian) (z : ℝ) (hz : ∀ i, h.eigenvalues i ≤ z) :
    (z • (1:Mat D) - A).PosSemidef := by
  let U : Mat D := h.eigenvectorUnitary
  have hu : U * star U = 1 := unitary.coe_mul_star_self _
  have diag_ps : (z • (1:Mat D) - asDiag h.eigenvalues).PosSemidef := by
    have eq : z • (1:Mat D) - asDiag h.eigenvalues =
        asDiag (fun i => z - h.eigenvalues i) := by
      apply Matrix.ext
      intro i j
      by_cases hi : i = j
      · simp [hi,asDiag,Matrix.smul_apply,Complex.real_smul]
      · simp [hi,asDiag,Matrix.one_apply,Matrix.diagonal_apply]
    rw [eq,asDiag,Matrix.posSemidef_diagonal_iff]
    exact fun i => Complex.zero_le_real.mpr (sub_nonneg.mpr (hz i))
  have eq : U * (z • 1 - asDiag h.eigenvalues) * star U = z • (1:Mat D) - A := by
    have dec : U * asDiag h.eigenvalues * star U = A := h.spectral_theorem.symm
    rw [mul_sub,sub_mul,mul_smul_comm,mul_one,smul_mul_assoc,hu,dec]
  rw [← eq]
  exact diag_ps.mul_mul_conjTranspose_same U

variable [Nonempty D]
theorem tr_pos_of_ps {A : Mat D} (ha : A.PosSemidef) (ne : A ≠ 0) :
    0 < (normalized D).tr A := by
  obtain ⟨hn,hz⟩ := overlap ha (Matrix.PosSemidef.one (n := D))
  rw [mul_one] at hn hz
  exact lt_of_le_of_ne hn fun e => ne (hz e.symm)

end Unbiased
