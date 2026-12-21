import Unbiased.ClosedExact

/-! The whole signed region. Its support function is attained for
each direction, including zero. -/
noncomputable section
namespace Unbiased
open Finset
open scoped ComplexOrder
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  [Nonempty L] [Fintype D] [DecidableEq D] [Nonempty D]

def Supports (L : Type*) [Fintype L] [Nonempty L] [DecidableEq L] (u : I → ℝ) : Prop :=
  ∀ w : I → ℝ, ∑ i, w i * u i ≤ peak L w

namespace Measurements
variable (M : Measurements I L D)

theorem signed_region (h : M.Algebraic) (hk : 2 ≤ Fintype.card I)
    (n2 : 2 ≤ Fintype.card L) (u : I → ℝ) :
    M.Exact u ↔ Supports L u := by
  refine ⟨fun he => M.exact_bound h hk he,fun hu => ?_⟩
  apply by_support M.closed_exact M.convex_exact
  intro w
  obtain ⟨v,hv,e⟩ := M.attained h hk n2 w
  exact ⟨v,hv,(hu w).trans_eq e.symm⟩

theorem exact_iff_score (h : M.Algebraic) (hk : 2 ≤ Fintype.card I)
    (n2 : 2 ≤ Fintype.card L) (u : I → ℝ) :
    M.Exact u ↔ ∃ G, Parent G ∧ M.score G = u := by
  constructor
  · rintro ⟨G,hG,e0⟩
    exact ⟨G,hG,M.exact_score (M.algebraic_proj h) e0⟩
  · rintro ⟨G,hG,rfl⟩
    exact (M.signed_region h hk n2 _).mpr (M.score_bound h hk hG)

omit [DecidableEq I] [Nonempty L] [DecidableEq L] [Fintype I] [Nonempty D] in
theorem ps_other (x : I) (b : L) : (1 - M.effect x b).PosSemidef := by
  classical
  have e0 := add_sum_erase univ (M.effect x) (mem_univ b)
  rw [M.complete] at e0
  rw [← eq_sub_of_add_eq' e0]
  exact ps_sum _ _ (fun _ _ => M.positive x _)

omit [Nonempty L] in
theorem score_box {G : Reports I L D} (par : Parent G) (x : I) :
    0 ≤ M.score G x ∧ M.score G x ≤ 1 := by
  rw [M.score_sum]
  refine ⟨sum_nonneg fun a _ => (overlap (M.positive x _) (par.positive a)).1,?_⟩
  calc
    _ ≤ ∑ a, 1 * (normalized D).tr (G a) :=
      sum_le_sum fun a _ => supporting_bound (by rw [one_smul]; exact M.ps_other x _) (par.positive a)
    _ = _ := by rw [← mul_sum,← map_sum,par.total,(normalized D).normalized,mul_one]

end Measurements
end Unbiased
