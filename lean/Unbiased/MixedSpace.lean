import Unbiased.SignedRegion
import Unbiased.States

/-! The exact compatibility body is the mixed-state joint numerical
range of every single string. -/
noncomputable section
namespace Unbiased.Measurements
open Finset
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  [Nonempty L] [Fintype D] [Nonempty D] [DecidableEq D] (M : Measurements I L D)

theorem mixed_bound (h : M.Algebraic) (hk : 2 ≤ Fintype.card I)
    (a : Labels I L) {T : Mat D} (s : Density T) (w : I → ℝ) :
    (∑ i, w i * M.expect a T i) ≤ peak L w := by
  rw [eval_pencil]
  have ht := supporting_bound (M.top_spec h hk w a).upper s.positive
  rwa [s.mass,mul_one] at ht

theorem mixed_max (h : M.Algebraic) (hk : 2 ≤ Fintype.card I)
    (a : Labels I L) (w : I → ℝ) :
    ∃ T, Density T ∧ (∑ i, w i * M.expect a T i) = peak L w := by
  obtain ⟨T,s,e⟩ := (M.top_spec h hk w a).density
  exact ⟨T,s,by rw [M.eval_pencil,e,map_smul,smul_eq_mul,s.mass,mul_one]⟩

theorem mixed_region (h : M.Algebraic) (hk : 2 ≤ Fintype.card I)
    (a : Labels I L) (u : I → ℝ) : M.Mixed a u ↔ Supports L u := by
  constructor
  · rintro ⟨T,s,rfl⟩
    exact M.mixed_bound h hk a s
  · intro hu
    apply by_support (M.mixed_compact a).isClosed (M.mixed_convex a)
    intro w
    obtain ⟨T,s,ht⟩ := M.mixed_max h hk a w
    exact ⟨M.expect a T,⟨T,s,rfl⟩,(hu w).trans_eq ht.symm⟩

theorem exact_iff_mixed (h : M.Algebraic) (hk : 2 ≤ Fintype.card I)
    (n2 : 2 ≤ Fintype.card L) (a : Labels I L) (u : I → ℝ) :
    M.Exact u ↔ M.Mixed a u :=
  (M.signed_region h hk n2 u).trans (M.mixed_region h hk a u).symm

omit [DecidableEq I] [Fintype I] [DecidableEq L] in
theorem average_overlap (x : I) (w : ℝ) {T : Mat D} (s : Density T) :
    (∑ b, w * (normalized D).tr (M.effect x b * T)) =
    (Fintype.card L:ℝ) * (w * freq L) := by
  rw [← mul_sum,← map_sum,← sum_mul,M.complete,one_mul,s.mass,mul_one,
    mul_comm (Fintype.card L:ℝ),mul_assoc,freq_size,mul_one]

omit [DecidableEq I] [Fintype I] [DecidableEq L] in
theorem pick_label (x : I) (w : ℝ) {T : Mat D} (s : Density T) :
    ∃ b, w * freq L ≤ w * (normalized D).tr (M.effect x b * T) := by
  by_contra! hn
  have hlt := sum_lt_sum_of_nonempty (univ_nonempty (α := L)) fun b _ => hn b
  rw [sum_const,card_univ,nsmul_eq_mul,M.average_overlap x w s] at hlt
  exact lt_irrefl _ hlt

end Unbiased.Measurements
