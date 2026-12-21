import Unbiased.ClosedExact

/-! Expectations against normalized positive matrices. The variable
is d times the usual trace-one density matrix, so that the same
normalized trace can be used throughout. -/
noncomputable section
namespace Unbiased
open Finset
open scoped ComplexOrder
variable {D : Type*} [Fintype D] [DecidableEq D] [Nonempty D]

structure Density (T : Mat D) : Prop where
  positive : T.PosSemidef
  mass : (normalized D).tr T = 1

theorem density_compact : IsCompact {T : Mat D | Density T} := by
  let B := {F : Unit → Mat D | (∀ a, (F a).PosSemidef) ∧
    (normalized D).tr (∑ a, F a) = 1}
  have e0 : {T : Mat D | Density T} = (fun F => F ()) '' B := by
    ext T
    constructor
    · intro h
      exact ⟨fun _ => T,⟨fun _ => h.positive,by simpa using h.mass⟩,rfl⟩
    · rintro ⟨F,⟨pos,hm⟩,rfl⟩
      exact ⟨pos (),by simpa using hm⟩
  rw [e0]
  exact fields_compact.image (continuous_apply ())

theorem Density.combine {T U : Mat D} (h : Density T) (g : Density U)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1) : Density (a • T + b • U) := by
  exact ⟨(ps_scale ha h.positive).add (ps_scale hb g.positive), by
    rw [map_add,map_smul,map_smul,h.mass,g.mass,smul_eq_mul,smul_eq_mul,mul_one,mul_one,he]⟩

theorem TopProjection.density {A Z : Mat D} {z : ℝ} (h : TopProjection A z Z) :
    ∃ T : Mat D, Density T ∧ A * T = z • T := by
  let c := (normalized D).tr Z
  have hc : 0 < c := tr_pos_of_ps h.positive h.nonzero
  refine ⟨c⁻¹ • Z,⟨ps_scale (inv_nonneg.mpr hc.le) h.positive,?_⟩,?_⟩
  · rw [map_smul,smul_eq_mul]
    exact inv_mul_cancel₀ hc.ne'
  · rw [mul_smul_comm,h.eigen,smul_comm]

namespace Measurements
variable {I L : Type*} [Fintype L] (M : Measurements I L D)

def expect (a : Labels I L) (T : Mat D) (x : I) : ℝ :=
  (normalized D).tr (M.effect x (a x) * T)

def Mixed (a : Labels I L) (u : I → ℝ) : Prop :=
  ∃ T, Density T ∧ M.expect a T = u

theorem mixed_compact (a : Labels I L) : IsCompact {u | M.Mixed a u} := by
  have ct : Continuous (M.expect a) :=
    continuous_pi fun x => norm_cts.comp (continuous_const.matrix_mul continuous_id)
  exact density_compact.image ct

theorem mixed_convex (a : Labels I L) : Convex ℝ {u | M.Mixed a u} := by
  rintro u ⟨T,h,rfl⟩ v ⟨U,g,rfl⟩ b c hb hc he
  refine ⟨_,h.combine g hb hc he,?_⟩
  funext i
  simp only [expect,mul_add,mul_smul_comm,map_add,map_smul,Pi.add_apply,Pi.smul_apply]

theorem eval_pencil [Fintype I] (a : Labels I L) (T : Mat D) (w : I → ℝ) :
    (∑ i, w i * M.expect a T i) = (normalized D).tr (M.pencil w a * T) := by
  rw [pencil,weighted_apply,sum_mul,map_sum]
  simp only [expect,smul_mul_assoc,map_smul,smul_eq_mul]

end Measurements
end Unbiased
