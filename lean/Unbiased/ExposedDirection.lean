import Unbiased.PeakDeriv
import Unbiased.Compatibility

noncomputable section
namespace Unbiased.Measurements
variable {D : Type*} [Fintype D] [Nonempty D] [DecidableEq D]
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [Nonempty L]
    [DecidableEq L] (M : Measurements I L D)

theorem exposed_direction (h : M.Algebraic) (hk : 2 ≤ Fintype.card I)
    (n2 : 2 ≤ Fintype.card L) {w : I → ℝ} (hw : ∃ j, 0 < w j) :
    ∃ u : I → ℝ, M.Exact u ∧ (∑ i, w i * u i) = peak L w ∧
      (∀ z, M.Exact z → (∑ i, w i * z i) = peak L w → z = u) ∧
      (∀ v : I → ℝ, HasDerivAt (fun t : ℝ => peak L (w + t • v)) (∑ i, v i * u i) 0) ∧
      ∀ a : Labels I L, Fintype.card D = (M.top w a).rank * Fintype.card L := by
  obtain ⟨j,hj⟩ := hw
  let a : Labels I L := fun _ => Classical.arbitrary L
  obtain ⟨T,s,e⟩ := M.mixed_max h hk a w
  refine ⟨M.expect a T,(M.exact_iff_mixed h hk n2 a _).mpr ⟨T,s,rfl⟩,e,?_,
    M.peak_deriv h hk hj a s e, fun b => M.top_rank h hk b hj⟩
  intro z hz he
  obtain ⟨U,r,rfl⟩ := (M.exact_iff_mixed h hk n2 a z).mp hz
  exact M.unique_expect h hk hj a r s he e
end Unbiased.Measurements
