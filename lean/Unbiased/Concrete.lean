import Unbiased.Tracial
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Basic.Complex.BigOperators
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Positivity

/-! The normalized real part of trace is a faithful tracial state. -/
noncomputable section
open Finset Matrix
namespace Unbiased
abbrev Mat (D : Type*) := Matrix D D ℂ
def freq (I : Type*) [Fintype I] : ℝ := (Fintype.card I : ℝ)⁻¹

theorem freq_pos (I : Type*) [Fintype I] [Nonempty I] : 0 < freq I := by
  have : 0 < Fintype.card I := Fintype.card_pos
  unfold freq
  positivity

theorem freq_size (I : Type*) [Fintype I] [Nonempty I] : freq I * Fintype.card I = 1 := by
  exact inv_mul_cancel₀ (by exact_mod_cast Fintype.card_pos.ne')

variable {D : Type*} [Fintype D] [DecidableEq D]

omit [DecidableEq D] in
theorem trace_gram (M : Mat D) :
    (trace (star M * M)).re = ∑ i, ∑ j, Complex.normSq (M j i) := by
  have e : trace (star M * M) =
      ((∑ i, ∑ j, Complex.normSq (M j i) : ℝ) : ℂ) := by
    simp only [trace,diag_apply,Matrix.mul_apply,star_eq_conjTranspose,conjTranspose_apply,
      Complex.star_def, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self]
  rw [e,Complex.ofReal_re]

omit [DecidableEq D] in
theorem gram_zero (M : Mat D) (h : (trace (star M * M)).re = 0) : M = 0 := by
  rw [trace_gram] at h
  have pos (i : D) := sum_nonneg (s := (univ : Finset D))
    (fun j _ => Complex.normSq_nonneg (M j i))
  ext j i
  have hi := (sum_eq_zero_iff_of_nonneg (fun i _ => pos i)).mp h i (mem_univ _)
  exact Complex.normSq_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg (M j i))).mp hi j (mem_univ _))

variable (D) [Nonempty D]
def normalized : State (Mat D) where
  tr :=
    { toFun := fun M => freq D * (trace M).re
      map_add' := by intros; rw [trace_add,Complex.add_re,mul_add]
      map_smul' := by
        intro a M
        simp only [trace_smul,Complex.smul_re, RingHom.id_apply, smul_eq_mul]
        ring }
  cyclic := by intro a b; simp only [LinearMap.coe_mk,AddHom.coe_mk,trace_mul_comm a b]
  normalized := by
    change freq D * (trace (1 : Mat D)).re = 1
    rw [trace_one,Complex.natCast_re,freq_size]
  positive := by
    intro M
    change 0 ≤ freq D * (trace (star M * M)).re
    rw [trace_gram]
    exact mul_nonneg (freq_pos D).le (sum_nonneg fun i _ =>
      sum_nonneg fun j _ => Complex.normSq_nonneg _)
  faithful := by
    intro M h
    change freq D * (trace (star M * M)).re = 0 at h
    exact gram_zero M ((mul_eq_zero.mp h).resolve_left (freq_pos D).ne')

theorem normalized_apply (M : Mat D) : (normalized D).tr M = freq D * (trace M).re := rfl
end Unbiased
