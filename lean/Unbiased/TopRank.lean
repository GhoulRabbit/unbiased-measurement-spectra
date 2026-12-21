import Unbiased.TwoSides
import Unbiased.OutcomeRanks

noncomputable section
open scoped ComplexOrder
namespace Unbiased.Measurements
variable {D : Type*} [Fintype D] [Nonempty D] [DecidableEq D]
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [Nonempty L]
    [DecidableEq L] (M : Measurements I L D)

theorem top_freq (h : M.Algebraic) (hk : 2 ≤ Fintype.card I)
    {w : I → ℝ} (a : Labels I L) {j : I} (hj : 0 < w j) :
    (normalized D).tr (M.top w a) = freq L := by
  have t := M.top_spec h hk w a
  obtain ⟨_,hc⟩ := M.compress_top h hk w a j
  exact (same_size (M.positive j (a j)) t.positive (M.algebraic_proj h j (a j))
    t.proj t.nonzero hc (M.no_kernel h hk a hj)).trans (M.trace_outcome h hk j (a j))

theorem top_rank (h : M.Algebraic) (hk : 2 ≤ Fintype.card I)
    {w : I → ℝ} (a : Labels I L) {j : I} (hj : 0 < w j) :
    Fintype.card D = (M.top w a).rank * Fintype.card L := by
  have e := M.top_freq h hk a hj
  have t := M.top_spec h hk w a
  rw [normalized_apply, projection_trace t.positive.isHermitian t.proj] at e
  have eq : (Fintype.card D:ℝ) = ((M.top w a).rank:ℝ) * Fintype.card L := by
    apply mul_left_cancel₀ (freq_pos D).ne'
    rw [freq_size, ← mul_assoc,e,freq_size]
  exact_mod_cast eq

theorem top_scalar (h : M.Algebraic) (hk : 2 ≤ Fintype.card I)
    {w : I → ℝ} (a : Labels I L) {j : I} (hj : 0 < w j) (i : I) :
    ScalarOn (M.top w a) (M.effect i (a i)) := by
  have t := M.top_spec h hk w a
  obtain ⟨c,hc⟩ := M.compress_top h hk w a i
  exact ⟨c, reverse_sandwich (M.positive i (a i)) t.positive (M.algebraic_proj h i (a i))
    t.proj ((M.top_freq h hk a hj).trans (M.trace_outcome h hk i (a i)).symm) hc⟩
end Unbiased.Measurements
