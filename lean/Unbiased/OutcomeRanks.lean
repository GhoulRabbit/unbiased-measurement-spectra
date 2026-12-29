import Unbiased.Hereditary

/-! All traces, hence all ranks, are forced by the cyclic condition. -/
noncomputable section
namespace Unbiased
open Finset
open scoped ComplexOrder
variable {D : Type*} [DecidableEq D] [Fintype D]

theorem projection_trace {A : Mat D} (h : A.IsHermitian) (p : A*A=A) :
    A.trace.re = (A.rank:ℝ) := by
  classical
  let U : Mat D := h.eigenvectorUnitary
  have ri : U * star U = 1 := Unitary.coe_mul_star_self _
  have hd : star U * A * U = asDiag h.eigenvalues := by
    simpa only [U, asDiag, Unitary.conjStarAlgAut_star_apply] using! h.conjStarAlgAut_star_eigenvectorUnitary
  have hp : asDiag h.eigenvalues * asDiag h.eigenvalues = asDiag h.eigenvalues := by
    rw [← hd, mul_assoc (star U * A) U, ← mul_assoc U, ← mul_assoc U, ri, one_mul,
      ← mul_assoc,mul_assoc (star U),p]
  have id (i : D) : h.eigenvalues i = if h.eigenvalues i ≠ 0 then 1 else 0 := by
    have eq := congrArg (fun T : Mat D => T i i) hp
    simp only [asDiag,Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply_eq] at eq
    have u : h.eigenvalues i * h.eigenvalues i = h.eigenvalues i := by exact_mod_cast eq
    split
    · rename_i hi; exact mul_left_cancel₀ hi (u.trans (mul_one _).symm)
    · simp_all only [ne_eq,not_not]
  have et := (same_spectrum h).2 1
  rw [asDiag_trace,pow_one] at et
  rw [et,Complex.ofReal_re,h.rank_eq_card_non_zero_eigs,Fintype.card_subtype]
  simp only [pow_one]
  exact (sum_congr rfl fun i _ => id i).trans (sum_boole _ _)

namespace Measurements
variable {I L : Type*} [Nonempty D] [Fintype I] [DecidableEq I]
  [Fintype L] [Nonempty L] (M : Measurements I L D)

theorem trace_outcome (h : M.Algebraic) (hk : 2 ≤ Fintype.card I)
    (x : I) (a : L) : (normalized D).tr (M.effect x a) = freq L := by
  let : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp hk
  obtain ⟨y,hy⟩ := exists_ne x
  have step (b : L) : (normalized D).tr (M.effect y b * M.effect x a) =
      freq L * (normalized D).tr (M.effect y b) := by
    have e := congrArg (normalized D).tr (M.pair h y x hy b a)
    rw [(normalized D).cyclic _ (M.effect y b),← mul_assoc,M.algebraic_proj h,map_smul,
      smul_eq_mul] at e
    exact e
  have g := sum_congr (s₁ := univ) rfl (fun b _ => step b)
  rw [← map_sum,← sum_mul,M.complete,one_mul,← mul_sum,← map_sum,M.complete,
    (normalized D).normalized,mul_one] at g
  exact g

theorem rank_size (h : M.Algebraic) (hk : 2 ≤ Fintype.card I)
    (x : I) (a : L) : Fintype.card D = (M.effect x a).rank * Fintype.card L := by
  have e := M.trace_outcome h hk x a
  rw [normalized_apply, projection_trace (M.positive x a).isHermitian (M.algebraic_proj h x a)] at e
  have eq : (Fintype.card D:ℝ) = ((M.effect x a).rank:ℝ) * Fintype.card L := by
    apply mul_left_cancel₀ (freq_pos D).ne'
    rw [freq_size, ← mul_assoc,e,freq_size]
  exact_mod_cast eq

theorem equal_ranks (h : M.Algebraic) (hk : 2 ≤ Fintype.card I) :
    ∃ r, M.EqualRank r := by
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  obtain ⟨a⟩ := (inferInstance : Nonempty L)
  refine ⟨_,M.rank_size h hk x a,fun i b => ?_⟩
  exact mul_right_cancel₀ (Fintype.card_pos (α := L)).ne'
    ((M.rank_size h hk i b).symm.trans (M.rank_size h hk x a))

end Measurements
end Unbiased
