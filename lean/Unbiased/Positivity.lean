import Unbiased.Measurements
import Mathlib.Analysis.Matrix.Order

/-! Vanishing deficit in the second moment forces every effect
to be idempotent, including when ranks have not been specified. -/
noncomputable section
namespace Unbiased
open Finset Matrix
open scoped ComplexOrder MatrixOrder
variable {D : Type*} [Fintype D] [DecidableEq D] [Nonempty D]

theorem overlap {P Q : Mat D} (h : P.PosSemidef) (g : Q.PosSemidef) :
    0 ≤ (normalized D).tr (P*Q) ∧ ((normalized D).tr (P*Q) = 0 → P*Q=0) := by
  obtain ⟨X,hX⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  obtain ⟨Y,hY⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp g.nonneg
  change P = star X * X at hX
  change Q = star Y * Y at hY
  rw [hX,hY]
  have e : (normalized D).tr (star X * X * (star Y * Y)) =
      (normalized D).tr (star (X * star Y) * (X * star Y)) := by
    rw [star_mul,star_star,← mul_assoc (_ * X) _ _, (normalized D).cyclic _ Y]
    simp only [mul_assoc]
  rw [e]
  refine ⟨(normalized D).positive _,fun hz => ?_⟩
  have zero := (normalized D).faithful _ hz
  rw [← mul_assoc (_ * X) _ _, mul_assoc (star X),zero,mul_zero,zero_mul]

namespace Measurements
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [Nonempty L]
  (M : Measurements I L D)

omit [Fintype I] [DecidableEq I] [Nonempty L] in
theorem effect_gap (x : I) (a : L) :
    0 ≤ (normalized D).tr (M.effect x a - M.effect x a ^ 2) ∧
    ((normalized D).tr (M.effect x a - M.effect x a ^ 2) = 0 →
      M.effect x a * M.effect x a = M.effect x a) := by
  classical
  let P := M.effect x a
  have e : P - P^2 = ∑ b ∈ univ.erase a, P * M.effect x b := by
    have e0 := univ.add_sum_erase (M.effect x) (mem_univ a)
    rw [M.complete] at e0
    have ha : (∑ b ∈ univ.erase a, M.effect x b) = 1-P := eq_sub_of_add_eq' e0
    rw [← mul_sum,ha,mul_sub,mul_one,pow_two]
  change 0 ≤ (normalized D).tr (P-P^2) ∧
    ((normalized D).tr (P-P^2) = 0 → P*P=P)
  rw [e,map_sum]
  have nn (b : L) : 0 ≤ (normalized D).tr (P * M.effect x b) :=
    (overlap (M.positive x a) (M.positive x b)).1
  refine ⟨sum_nonneg (fun b _ => nn b),fun h => ?_⟩
  have z : P-P^2 = 0 := by
    rw [e]
    refine sum_eq_zero fun b hb => ?_
    exact (overlap (M.positive x a) (M.positive x b)).2
      ((sum_eq_zero_iff_of_nonneg (fun b _ => nn b)).mp h b hb)
  rw [pow_two] at z
  exact (sub_eq_zero.mp z).symm

theorem deficit_formula (x : I) : M.deficit x = freq (Labels I L) *
    ∑ a : Labels I L, (normalized D).tr (M.effect x (a x) - M.effect x (a x)^2) := by
  rw [deficit, ← M.mass x, ← map_sub]
  rw [law,avg_apply]
  simp only [Pi.sub_apply,Pi.pow_apply,op,selected]

theorem deficit_pos (x : I) : 0 ≤ M.deficit x := by
  rw [M.deficit_formula]
  exact mul_nonneg (freq_pos _).le (sum_nonneg fun a _ => (M.effect_gap x (a x)).1)

theorem projection (x : I) (h : M.deficit x = 0) (b : L) :
    M.effect x b * M.effect x b = M.effect x b := by
  rw [M.deficit_formula] at h
  have hz := (mul_eq_zero.mp h).resolve_left (freq_pos _).ne'
  exact (M.effect_gap x b).2 ((sum_eq_zero_iff_of_nonneg
    (fun a _ => (M.effect_gap x (a x)).1)).mp hz (fun _ => b) (mem_univ _))

end Measurements
end Unbiased
