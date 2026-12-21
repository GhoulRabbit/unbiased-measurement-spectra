import Unbiased.UniqueExpect
import Unbiased.MaxContinuity
import Unbiased.MixedSpace

noncomputable section
namespace Unbiased.Measurements
variable {D : Type*} [Fintype D] [Nonempty D] [DecidableEq D]
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [Nonempty L]
    [DecidableEq L] (M : Measurements I L D)

theorem peak_deriv (h : M.Algebraic) (hk : 2 ≤ Fintype.card I)
    {w : I → ℝ} {j : I} (hj : 0 < w j) (a : Labels I L) {T : Mat D}
    (s : Density T) (ht : ∑ i, w i * M.expect a T i = peak L w) (v : I → ℝ) :
    HasDerivAt (fun t : ℝ => peak L (w + t • v)) (∑ i, v i * M.expect a T i) 0 := by
  let K := {u | M.Mixed a u}
  letI : CompactSpace K := isCompact_iff_compactSpace.mp (M.mixed_compact a)
  let F (q : I → ℝ) (u : K) := ∑ i, q i * u.val i
  have ct (q : I → ℝ) : Continuous (F q) :=
    continuous_finset_sum _ fun i _ =>
      continuous_const.mul ((continuous_apply i).comp continuous_subtype_val)
  have lin (t : ℝ) (u : K) : F (w + t • v) u = F w u + t * F v u := by
    simp only [F,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,
      Finset.sum_add_distrib,Finset.mul_sum]
  have mx (t : ℝ) : ∃ u : K, F (w + t • v) u = peak L (w + t • v) := by
    obtain ⟨U,r,e⟩ := M.mixed_max h hk a (w + t • v)
    exact ⟨⟨_,U,r,rfl⟩,e⟩
  choose x ex using mx
  have best (t : ℝ) (u : K) : F w u + t * F v u ≤ F w (x t) + t * F v (x t) := by
    rw [← lin,← lin,ex]
    exact (M.mixed_region h hk a u.val).mp u.property _
  have at0 : F w (x 0) = peak L w := by simpa using ex 0
  have only (u : K) (hu : F w (x 0) ≤ F w u) : u.val = M.expect a T := by
    have eq : F w u = peak L w :=
      le_antisymm ((M.mixed_region h hk a u.val).mp u.property w) (at0 ▸ hu)
    obtain ⟨U,r,e⟩ := u.property
    rw [← e]
    apply M.unique_expect h hk hj a r s _ ht
    rw [e]
    exact eq
  have diff := max_deriv (ct w) (ct v) x best
    (fun u hu => Subtype.ext ((only u hu).trans (only (x 0) le_rfl).symm))
  have val : F v (x 0) = ∑ i, v i * M.expect a T i := by
    unfold F
    rw [only (x 0) le_rfl]
  have fn : (fun t : ℝ => peak L (w + t • v)) = fun t => F w (x t) + t * F v (x t) :=
    funext fun t => (ex t).symm.trans (lin t _)
  rw [fn,← val]
  exact diff
end Unbiased.Measurements
