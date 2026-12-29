import Mathlib.Algebra.Module.BigOperators
import Unbiased.Tracial

/-! Before the first non-scalar compression, mixed terms factor under the trace. -/
noncomputable section
open Finset
namespace Unbiased.Step
variable {R : Type*} [Ring R] [Algebra ℝ R] [StarRing R] (s : Step R)

def centered (k : ℕ) : R := s.C k - s.m k • s.P
def error (k : ℕ) : ℝ := s.law.tr (star (s.centered k) * s.centered k)
def Accurate (p : ℕ) : Prop := ∀ k < p, s.C k = s.m k • s.P

theorem error_nonneg (k : ℕ) : 0 ≤ s.error k := s.law.positive _

theorem error_zero {k : ℕ} : s.error k = 0 ↔ s.C k = s.m k • s.P := by
  constructor
  · exact fun h => sub_eq_zero.mp (s.law.faithful (s.centered k) h)
  · intro h
    simp [error, centered, h]

theorem centered_cancel (k : ℕ) : s.law.tr (s.centered k) = 0 := by
  rw [centered, map_sub, map_smul, s.trC, smul_eq_mul, w, mul_comm, sub_self]

theorem P_centered (k : ℕ) : s.P * s.centered k = s.centered k := by
  rw [centered, mul_sub, s.pc, mul_smul_comm, s.proj]

theorem offset {p : ℕ} (ha : s.Accurate p) (k : ℕ) (hk : k ≤ p) :
    ∃ a : ℝ, s.D k = s.C k + a • s.P := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => exact ⟨0, by simp⟩
    | succ k =>
      have pair (i : ℕ) (hi : i ∈ range (k+1)) :
          ∃ a : ℝ, s.C (k-i) * s.D i = a • s.P := by
        have lt := mem_range.mp hi
        obtain ⟨u,hu⟩ := ih i lt (by omega)
        refine ⟨s.m (k-i) * (s.m i + u), ?_⟩
        rw [hu,ha _ (show i < p by omega), ha _ (show k-i < p by omega), ← add_smul,
          smul_mul_assoc, mul_smul_comm, s.proj, mul_smul]
      choose! b hb using pair
      refine ⟨∑ i ∈ range (k+1), b i, ?_⟩
      rw [s.D_expand, sum_smul]
      exact congrArg _ (sum_congr rfl hb)

theorem factor_of_early {p : ℕ} (ha : s.Accurate p) (i j : ℕ) (lt : i < p ∨ j < p) :
    s.law.tr (s.D i * s.C j) = s.X i 0 * s.m j := by
  rw [← s.trD]
  rcases lt with lt|lt
  · obtain ⟨u,hu⟩ := s.offset ha i lt.le
    rw [hu, ha i lt, ← add_smul, smul_mul_assoc, s.pc, map_smul, map_smul, s.trC,
      smul_eq_mul, smul_eq_mul, w, mul_assoc]
  · rw [ha j lt, mul_smul_comm, s.dp, map_smul, smul_eq_mul, mul_comm]

variable [StarModule ℝ R]

theorem centered_star (k : ℕ) : star (s.centered k) = s.centered k := by
  simp only [centered, C, star_sub, star_mul, star_pow, s.hA, s.hP, star_smul, star_trivial,
    mul_assoc]

theorem first_square {p : ℕ} (ha : s.Accurate p) :
    s.law.tr (s.D p * s.C p) = s.X p 0 * s.m p + s.error p := by
  have hc : s.C p = s.centered p + s.m p • s.P := (sub_add_cancel _ _).symm
  obtain ⟨u,hu⟩ := s.offset ha p le_rfl
  have hd : s.D p = s.centered p + (s.m p + u) • s.P := by rw [hu,hc,add_smul,add_assoc]
  calc
    _ = s.law.tr (s.D p * s.centered p) + s.m p * s.law.tr (s.D p) := by
      rw [hc,mul_add,mul_smul_comm,s.dp,map_add,map_smul,smul_eq_mul]
    _ = _ := by
      have he : s.law.tr (s.D p * s.centered p) = s.error p := by
        rw [hd, add_mul, smul_mul_assoc, s.P_centered, map_add, map_smul, s.centered_cancel,
          smul_zero, add_zero, error, s.centered_star]
      rw [he, s.trD, mul_comm, add_comm]

theorem mixed {p : ℕ} (ha : s.Accurate p) (i j : ℕ) (b : i+j ≤ 2*p) :
    s.law.tr (s.D i * s.C j) =
      s.X i 0 * s.m j + if i=p ∧ j=p then s.error p else 0 := by
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    exact s.first_square ha
  · rw [add_zero]
    exact s.factor_of_early ha i j (by omega)

end Unbiased.Step
