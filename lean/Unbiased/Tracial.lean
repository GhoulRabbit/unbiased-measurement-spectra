import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Star.SelfAdjoint
import Mathlib.Basic.Real.Star
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel

/-! A single increment of a tracial moment sequence. -/
noncomputable section
open Finset
namespace Unbiased
variable {R : Type*} [Ring R] [Algebra ℝ R] [StarRing R]

structure State (R : Type*) [Ring R] [Algebra ℝ R] [StarRing R] where
  tr : R →ₗ[ℝ] ℝ
  cyclic : ∀ x y, tr (x*y) = tr (y*x)
  normalized : tr 1 = 1
  positive : ∀ x, 0 ≤ tr (star x * x)
  faithful : ∀ x, tr (star x * x) = 0 → x = 0

structure Step (R : Type*) [Ring R] [Algebra ℝ R] [StarRing R] where
  law : State R
  A : R
  P : R
  hA : star A = A
  hP : star P = P
  proj : P*P=P
  indep : ∀ k : ℕ, law.tr (P * A^k) = law.tr P * law.tr (A^k)

namespace Step
variable (s : Step R)

def C (k : ℕ) : R := s.P * s.A^k * s.P
def D (k : ℕ) : R := s.P * (s.A+s.P)^k * s.P
def X (i j : ℕ) : ℝ := s.law.tr (s.P * (s.A+s.P)^i * s.A^j)
def m (k : ℕ) : ℝ := s.law.tr (s.A^k)
def w : ℝ := s.law.tr s.P

@[simp] theorem m_zero : s.m 0 = 1 := by simp [m, s.law.normalized]
@[simp] theorem C_zero : s.C 0 = s.P := by simp [C, s.proj]
@[simp] theorem D_zero : s.D 0 = s.P := by simp [D, s.proj]

theorem cp (k : ℕ) : s.C k * s.P = s.C k := by
  unfold C
  rw [mul_assoc (s.P * _), s.proj]

theorem pc (k : ℕ) : s.P * s.C k = s.C k := by
  simp only [C, ← mul_assoc, s.proj]

theorem dp (k : ℕ) : s.D k * s.P = s.D k := by
  unfold D
  rw [mul_assoc (s.P * _), s.proj]

theorem compress_trace (Z : R) : s.law.tr (s.P * Z * s.P) = s.law.tr (s.P * Z) := by
  rw [s.law.cyclic, ← mul_assoc, s.proj]

theorem trC (k : ℕ) : s.law.tr (s.C k) = s.w * s.m k :=
  (s.compress_trace _).trans (s.indep _)

theorem trD (k : ℕ) : s.law.tr (s.D k) = s.X k 0 := by
  simp only [D, X, s.compress_trace, pow_zero, mul_one]

theorem X_zero (k : ℕ) : s.X 0 k = s.w * s.m k := by
  simpa only [X, w, m, pow_zero, mul_one] using s.indep k

theorem X_succ (i j : ℕ) :
    s.X (i+1) j = s.X i (j+1) + s.law.tr (s.D i * s.C j) := by
  unfold X C D
  rw [pow_succ (s.A+s.P), pow_succ' s.A j, mul_add, mul_add, add_mul, map_add]
  congr 1
  · simp only [mul_assoc]
  · rw [← mul_assoc (_ * s.P) _ s.P, s.law.cyclic _ s.P]
    simp only [← mul_assoc, s.proj]
    rw [mul_assoc (s.P * (s.A + s.P)^i) s.P s.P, s.proj]

omit [Algebra ℝ R] [StarRing R] in
theorem telescoping (B A : R) (m : ℕ) :
    B^(m+1) - A^(m+1) = ∑ i ∈ range (m+1), A^(m-i) * (B-A) * B^i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, Nat.sub_self, pow_zero, one_mul]
    have eq : ∑ i ∈ range (m+1), A^(m+1-i) * (B-A) * B^i =
        A * ∑ i ∈ range (m+1), A^(m-i) * (B-A) * B^i := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [show m+1-i=m-i+1 by have := mem_range.mp hi; omega, pow_succ']
      simp only [mul_assoc]
    rw [eq, ← ih, pow_succ' B (m+1), pow_succ' A (m+1)]
    noncomm_ring

theorem increment (k : ℕ) :
    s.law.tr ((s.A+s.P)^(k+1)) = s.m (k+1) + ∑ i ∈ range (k+1), s.X i (k-i) := by
  rw [← sub_eq_iff_eq_add', m, ← map_sub, telescoping, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [add_sub_cancel_left, mul_assoc, s.law.cyclic]
  rfl

theorem D_expand (k : ℕ) : s.D (k+1) =
    s.C (k+1) + ∑ i ∈ range (k+1), s.C (k-i) * s.D i := by
  rw [← sub_eq_iff_eq_add', C, D, ← sub_mul, ← mul_sub, telescoping, mul_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [add_sub_cancel_left, C, D]
  simp only [mul_assoc]
  rw [← mul_assoc s.P s.P, s.proj]

end Step
end Unbiased
