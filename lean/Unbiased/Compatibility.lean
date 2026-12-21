import Unbiased.Truncating

/-! Compatibility of the uniformly noisy and arbitrarily noisy
versions. The signed statement uses the full real box and its
supporting inequalities in all directions. -/
noncomputable section
namespace Unbiased.Measurements
open Finset
open scoped ComplexOrder
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  [Nonempty L] [Fintype D] [DecidableEq D] [Nonempty D] (M : Measurements I L D)

theorem exact_above (h : M.Algebraic) (n2 : 2 ≤ Fintype.card L)
    {u v : I → ℝ} (hv : M.Exact v) (le : ∀ i, u i ≤ v i) : M.Dominates u := by
  obtain ⟨G,par,ex⟩ := hv
  have sc := M.exact_score (M.algebraic_proj h) ex
  refine ⟨G,par,fun i b => ?_⟩
  have ui := (M.score_box par i).2
  rw [sc] at ui
  have pos : 0 ≤ (1-v i) / ((Fintype.card L : ℝ)-1) :=
    div_nonneg (sub_nonneg.mpr ui) (sub_nonneg.mpr (by exact_mod_cast
      (show 1 ≤ Fintype.card L by omega)))
  rw [ex,channel,add_sub_right_comm,← sub_smul]
  exact (ps_scale (sub_nonneg.mpr (le i)) (M.positive i b)).add
    (ps_scale pos (M.ps_other i b))

theorem arbitrary_noise (h : M.Algebraic) (hk : 2 ≤ Fintype.card I)
    (n2 : 2 ≤ Fintype.card L) (u : I → ℝ) :
    (M.Dominates u ↔ PositiveSupports L u) ∧
    (M.Dominates u ↔ M.Exact (raiseFloor L u)) := by
  have e1 : M.Dominates u → PositiveSupports L u := M.dominates_bound h hk
  have e2 : PositiveSupports L u → M.Exact (raiseFloor L u) :=
    fun hs => (M.signed_region h hk n2 _).mpr (M.raise_supports h hk hs)
  have e3 : M.Exact (raiseFloor L u) → M.Dominates u :=
    fun he => M.exact_above h n2 he fun _ => le_max_left _ _
  exact ⟨⟨e1,e3 ∘ e2⟩,⟨e2 ∘ e1,e3⟩⟩

theorem compatibility (h : M.Algebraic) (hk : 2 ≤ Fintype.card I)
    (n2 : 2 ≤ Fintype.card L) (u : I → ℝ) (lo : ∀ i, freq L ≤ u i) :
    (M.Dominates u ↔ M.Exact u) ∧ (M.Exact u ↔ PositiveSupports L u) := by
  have e0 : raiseFloor L u = u := funext fun i => max_eq_left (lo i)
  have eqs := M.arbitrary_noise h hk n2 u
  rw [e0] at eqs
  exact ⟨eqs.2,eqs.2.symm.trans eqs.1⟩

theorem signed_compatibility (h : M.Algebraic) (hk : 2 ≤ Fintype.card I)
    (n2 : 2 ≤ Fintype.card L) (u : I → ℝ) (a : Labels I L) :
    (M.Exact u ↔ Supports L u) ∧
    (M.Exact u ↔ M.Mixed a u) ∧
    (M.Exact u ↔ ∃ G, Parent G ∧ M.score G = u) ∧
    (M.Exact u → ∀ i, 0 ≤ u i ∧ u i ≤ 1) := by
  refine ⟨M.signed_region h hk n2 u, M.exact_iff_mixed h hk n2 a u,
    M.exact_iff_score h hk n2 u,?_⟩
  intro h1
  obtain ⟨G,par,rfl⟩ := (M.exact_iff_score h hk n2 _).mp h1
  exact M.score_box par

end Unbiased.Measurements
