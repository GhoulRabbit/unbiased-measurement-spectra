import Unbiased.ThroughSelf

/-! Replacing one outcome in an optimal string controls the
corresponding overlap. A positively weighted projection is
injective on the entire leading subspace. -/
noncomputable section
namespace Unbiased
open Finset
open scoped ComplexOrder
variable {D : Type*} [Fintype D] [Nonempty D] [DecidableEq D]

theorem state_from_column {A P W : Mat D} {z : ℝ} (non : W ≠ 0)
    (hw : A * W = z • W) (kill : P * W = 0) :
    ∃ T : Mat D, Density T ∧ A * T = z • T ∧ P * T = 0 := by
  let c := (normalized D).tr (W * star W)
  have pos : (W * star W).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose W
  have hc : 0 < c := by
    apply tr_pos_of_ps pos
    intro he
    apply non
    apply (normalized D).faithful
    rw [(normalized D).cyclic,he,map_zero]
  refine ⟨c⁻¹ • (W * star W),⟨ps_scale (inv_nonneg.mpr hc.le) pos,?_⟩,?_,?_⟩
  · rw [map_smul,smul_eq_mul]
    exact inv_mul_cancel₀ hc.ne'
  · rw [mul_smul_comm,← mul_assoc,hw,smul_mul_assoc,smul_comm]
  · rw [mul_smul_comm,← mul_assoc,kill,zero_mul,smul_zero]

namespace Measurements
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [Nonempty L]
  [DecidableEq L] (M : Measurements I L D)

theorem sign_comparison (h : M.Algebraic) (hk : 2 ≤ Fintype.card I)
    {w : I → ℝ} {a : Labels I L} {T : Mat D} (s : Density T)
    (hit : ∑ i, w i * M.expect a T i = peak L w) (j : I) :
    w j * freq L ≤ w j * M.expect a T j := by
  obtain ⟨b,hb⟩ := M.pick_label j (w j) s
  let c := Function.update a j b
  have better := (M.mixed_bound h hk c s w).trans_eq hit.symm
  rw [← sum_erase_add _ _ (mem_univ j),← sum_erase_add _ (fun i => w i * M.expect a T i)
    (mem_univ j)] at better
  have same : ∑ i ∈ univ.erase j, w i * M.expect c T i =
      ∑ i ∈ univ.erase j, w i * M.expect a T i := by
    refine sum_congr rfl fun i hi => ?_
    simp only [expect,c,Function.update_of_ne (mem_erase.mp hi).1]
  rw [same] at better
  have own := le_of_add_le_add_left better
  simp only [expect,c,Function.update_self] at own
  exact hb.trans own

theorem no_kernel (h : M.Algebraic) (hk : 2 ≤ Fintype.card I)
    {w : I → ℝ} (a : Labels I L) {j : I} (hj : 0 < w j)
    {W : Mat D} (hw : M.top w a * W = W) (hz : M.effect j (a j) * W = 0) :
    W = 0 := by
  by_contra ne
  have eigen : M.pencil w a * W = peak L w • W := by
    calc
      _ = M.pencil w a * (M.top w a * W) := by rw [hw]
      _ = _ := by rw [← mul_assoc,(M.top_spec h hk w a).eigen,smul_mul_assoc,hw]
  obtain ⟨T,s,ht,hz'⟩ := state_from_column ne eigen hz
  have hit : ∑ i, w i * M.expect a T i = peak L w := by
    rw [eval_pencil,ht,map_smul,smul_eq_mul,s.mass,mul_one]
  have lower := M.sign_comparison h hk s hit j
  rw [expect,hz',map_zero,mul_zero] at lower
  exact not_le_of_gt (mul_pos hj (freq_pos L)) lower

end Measurements
end Unbiased
