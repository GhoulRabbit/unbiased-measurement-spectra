import Unbiased.FirstSquare
import Mathlib.Order.Interval.Finset.Nat

/-! Finite comparison with a reference step whose compressions are all scalar. -/
noncomputable section
open Finset
namespace Unbiased.Step
variable {R S : Type*} [Ring R] [Algebra ℝ R] [StarRing R] [StarModule ℝ R]
  [Ring S] [Algebra ℝ S] [StarRing S] (s : Step R) (t : Step S)

def Scalar (t : Step S) : Prop := ∀ i : ℕ, t.C i = t.m i • t.P

theorem scalar_factor (full : t.Scalar) (i j : ℕ) :
    t.law.tr (t.D i * t.C j) = t.X i 0 * t.m j := by
  rw [full j, mul_smul_comm, t.dp, map_smul, t.trD, smul_eq_mul, mul_comm]

theorem compareX {p : ℕ} (ha : s.Accurate p) (full : t.Scalar) (hw : s.w = t.w)
    (hm : ∀ k ≤ 2*p+1, s.m k = t.m k) (i j : ℕ) (b : i+j ≤ 2*p+1) :
    s.X i j = t.X i j + if i+j=2*p+1 ∧ p<i then s.error p else 0 := by
  induction i generalizing j with
  | zero =>
    rw [s.X_zero,t.X_zero,hw,hm j (by omega)]
    simp
  | succ i ih =>
    rw [s.X_succ,t.X_succ,s.mixed ha i j (by omega),t.scalar_factor full,
      ih (j+1) (by omega), ih 0 (by omega), hm j (by omega)]
    rw [ite_eq_right (show ¬(i+0 = 2*p+1 ∧ p<i) by omega), add_zero]
    split_ifs <;> first | omega | ring

omit [StarModule ℝ R] in
theorem defect_sum (p : ℕ) :
    (∑ i ∈ range (2*p+2), if p<i then s.error p else 0) = (p+1:ℝ)*s.error p := by
  rw [← sum_filter]
  have h : (range (2*p+2)).filter (fun i => p<i) = Ico (p+1) (2*p+2) := by
    ext i
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [h,sum_const,Nat.card_Ico,nsmul_eq_mul,show 2*p+2-(p+1)=p+1 by omega]
  push_cast
  rfl

theorem compare_increment {p : ℕ} (ha : s.Accurate p) (full : t.Scalar) (hw : s.w = t.w)
    (hm : ∀ k ≤ 2*p+1, s.m k = t.m k) (k : ℕ) (b : k ≤ 2*p+1) :
    s.law.tr ((s.A+s.P)^(k+1)) - t.law.tr ((t.A+t.P)^(k+1)) =
      (s.m (k+1) - t.m (k+1)) +
        if k=2*p+1 then (p+1:ℝ)*s.error p else 0 := by
  rw [s.increment,t.increment,add_sub_add_comm,← sum_sub_distrib]
  congr 1
  split
  · rename_i h
    subst k
    rw [← s.defect_sum]
    refine sum_congr (by ring_nf) fun i hi => ?_
    have := mem_range.mp hi
    rw [s.compareX t ha full hw hm _ _ (by omega),add_sub_cancel_left]
    split_ifs <;> first | rfl | omega
  · refine sum_eq_zero fun i hi => ?_
    have := mem_range.mp hi
    rw [s.compareX t ha full hw hm _ _ (by omega), ite_eq_right (by omega), add_zero, sub_self]

end Unbiased.Step
