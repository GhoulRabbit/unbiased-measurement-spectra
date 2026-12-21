import Unbiased.ExposedDirection
import Unbiased.Envelope

noncomputable section
namespace Unbiased
variable {I : Type*} [Fintype I]

def linScore (u : I → ℝ) : (I → ℝ) →L[ℝ] ℝ :=
  ∑ i, u i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i

theorem linScore_apply (u w : I → ℝ) : linScore u w = ∑ i, w i * u i := by
  simp [linScore, ContinuousLinearMap.sum_apply, mul_comm]

theorem linScore_cont : Continuous (linScore (I := I)) :=
  continuous_finset_sum _ fun i _ => (continuous_apply i).smul continuous_const

namespace Measurements
variable {D : Type*} [Fintype D] [Nonempty D] [DecidableEq D]
variable {L : Type*} [DecidableEq I] [Fintype L] [Nonempty L]
    [DecidableEq L] (M : Measurements I L D)

theorem peak_gradient (h : M.Algebraic) (hk : 2 ≤ Fintype.card I)
    (n2 : 2 ≤ Fintype.card L) {w : I → ℝ} (hw : ∃ j, 0 < w j)
    {u : I → ℝ} (hu : M.Exact u) (hit : ∑ i, w i * u i = peak L w) :
    HasFDerivAt (peak L) (linScore u) w := by
  let a : Labels I L := fun _ => Classical.arbitrary L
  let K := {v | M.Mixed a v}
  letI : CompactSpace K := isCompact_iff_compactSpace.mp (M.mixed_compact a)
  let g : K → (I → ℝ) →L[ℝ] ℝ := fun v => linScore v.val
  have attain (q : I → ℝ) : ∃ v : K, g v q = peak L q := by
    obtain ⟨T,s,e⟩ := M.mixed_max h hk a q
    refine ⟨⟨_,T,s,rfl⟩,?_⟩
    exact (linScore_apply _ _).trans e
  choose x ex using attain
  have best (q : I → ℝ) (y : K) : g y q ≤ g (x q) q := by
    rw [ex]
    exact (linScore_apply _ _).trans_le ((M.mixed_region h hk a _).mp y.property q)
  obtain ⟨z,_,_,uniq,_,_⟩ := M.exposed_direction h hk n2 hw
  have only (y : K) (hy : g (x w) w ≤ g y w) : y.val = u := by
    have e : g y w = peak L w := (le_antisymm (best w y) hy).trans (ex w)
    exact (uniq _ ((M.exact_iff_mixed h hk n2 a _).mpr y.property)
      ((linScore_apply _ _).symm.trans e)).trans (uniq u hu hit).symm
  have diff := envelope (g := g) (linScore_cont.comp continuous_subtype_val) x best w
    (fun y hy => Subtype.ext ((only y hy).trans (only (x w) le_rfl).symm))
  have e : g (x w) = linScore u := congrArg linScore (only (x w) le_rfl)
  rw [e,funext ex] at diff
  exact diff

theorem gradient_parent (h : M.Algebraic) (hk : 2 ≤ Fintype.card I)
    (n2 : 2 ≤ Fintype.card L) {w : I → ℝ} (hw : ∃ j, 0 < w j) :
    let G := freq (Labels I L) • ((freq L)⁻¹ • M.top w)
    Parent G ∧ (∀ x b, marginal x b G =
        channel (Fintype.card L) (M.score G x) (M.effect x b)) ∧
      HasFDerivAt (peak L) (linScore (M.score G)) w := by
  obtain ⟨j,hj⟩ := hw
  let a : Labels I L := fun _ => Classical.arbitrary L
  have agg := M.sharp h hk n2 w a
  dsimp only at agg
  rw [M.top_freq h hk a hj] at agg
  exact ⟨agg.1,agg.2.1,M.peak_gradient h hk n2 ⟨j,hj⟩ ⟨_,agg.1,agg.2.1⟩ agg.2.2⟩

end Measurements
end Unbiased
