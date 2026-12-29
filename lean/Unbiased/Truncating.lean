import Unbiased.MixedSpace

/-! For the lower-bound problem, directions with negative coordinates
can be removed by changing labels at the discarded coordinates. -/
noncomputable section
namespace Unbiased
open Finset
open scoped ComplexOrder
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  [Nonempty L] [Fintype D] [Nonempty D] [DecidableEq D]

def PositiveSupports (L : Type*) [Fintype L] [DecidableEq L] [Nonempty L]
    (u : I → ℝ) : Prop := ∀ w : I → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i * u i ≤ peak L w

def raiseFloor (L : Type*) [Fintype L] (u : I → ℝ) (i : I) : ℝ := max (u i) (freq L)

namespace Measurements
variable (M : Measurements I L D)

theorem raise_supports (h : M.Algebraic) (hk : 2 ≤ Fintype.card I)
    {u : I → ℝ} (s : PositiveSupports L u) : Supports L (raiseFloor L u) := by
  intro w
  let keep (i : I) := 0 ≤ w i ∧ freq L ≤ u i
  let : DecidablePred keep := fun i => inferInstanceAs (Decidable (0 ≤ w i ∧ freq L ≤ u i))
  let v (i : I) := if keep i then w i else 0
  have vp (i) : 0 ≤ v i := by
    unfold v
    split
    · rename_i h0; exact h0.1
    · exact le_rfl
  obtain ⟨a⟩ := (inferInstance : Nonempty (Labels I L))
  obtain ⟨T,st,att⟩ := M.mixed_max h hk a v
  choose b hb using fun i => M.pick_label i (w i) st
  let c (i : I) := if keep i then a i else b i
  have point (i : I) :
      w i * raiseFloor L u i - w i * M.expect c T i ≤
        v i * u i - v i * M.expect a T i := by
    by_cases e0 : keep i
    · simp only [v,e0,ite_true,raiseFloor,max_eq_left e0.2,expect,c,le_refl]
    · have h0 : w i * max (u i) (freq L) ≤ w i * freq L := by
        by_cases hw : 0 ≤ w i
        · rw [max_eq_right (le_of_not_ge fun hu => e0 ⟨hw,hu⟩)]
        · exact mul_le_mul_of_nonpos_left (le_max_right _ _) (le_of_not_ge hw)
      simp only [v,ite_eq_right e0,zero_mul,sub_self,sub_nonpos,raiseFloor,c,expect]
      exact h0.trans (hb i)
  have combined := sum_le_sum (s := univ) fun i _ => point i
  rw [sum_sub_distrib,sum_sub_distrib,att] at combined
  exact (sub_nonpos.mp (combined.trans (sub_nonpos.mpr (s v vp)))).trans
    (M.mixed_bound h hk c st w)

omit [Nonempty L] in
theorem dominates_score (proj : M.Projective) {u : I → ℝ} {G : Reports I L D}
    (hg : ∀ i b, (marginal i b G - u i • M.effect i b).PosSemidef) (x : I) :
    u x ≤ M.score G x := by
  have step (b : L) : u x * (normalized D).tr (M.effect x b) ≤
      (normalized D).tr (M.effect x b * marginal x b G) := by
    have hz := (overlap (M.positive x b) (hg x b)).1
    rwa [mul_sub,mul_smul_comm,proj,map_sub,map_smul,smul_eq_mul,sub_nonneg] at hz
  have res := sum_le_sum (s := univ) fun b _ => step b
  rw [← mul_sum,← map_sum,M.complete,(normalized D).normalized,mul_one] at res
  exact res

theorem dominates_bound (h : M.Algebraic) (hk : 2 ≤ Fintype.card I)
    {u : I → ℝ} (hu : M.Dominates u) : PositiveSupports L u := by
  obtain ⟨G,par,hg⟩ := hu
  intro w vp
  exact (sum_le_sum (s := univ) fun x _ =>
    mul_le_mul_of_nonneg_left (M.dominates_score (M.algebraic_proj h) hg x) (vp x)).trans
      (M.score_bound h hk par w)

end Measurements
end Unbiased
