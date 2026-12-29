import Unbiased.CompareStep
import Mathlib.Tactic.Positivity

/-! All possible orders of the settings. An outcome string can be incorporated
by evaluating the tracial state on a direct product of matrix algebras. -/
noncomputable section
open Finset
namespace Unbiased
variable {R S I : Type*} [Ring R] [Algebra ℝ R] [StarRing R]
  [Ring S] [Algebra ℝ S] [StarRing S] [DecidableEq I]

structure Ensemble (I R : Type*) [Ring R] [Algebra ℝ R] [StarRing R] where
  law : State R
  P : I → R
  symm : ∀ x, star (P x) = P x
  proj : ∀ x, P x * P x = P x
  indep : ∀ (J : Finset I) x, x ∉ J → ∀ k : ℕ,
    law.tr (P x * (∑ i ∈ J, P i)^k) = law.tr (P x) * law.tr ((∑ i ∈ J, P i)^k)

structure Model (S : Type*) [Ring S] [Algebra ℝ S] [StarRing S] where
  atStep : ℕ → Step S
  scalar : ∀ j, (atStep j).Scalar
  start : ∀ k, (atStep 0).m k = if k = 0 then 1 else 0
  transfer : ∀ j k, (atStep (j+1)).m k =
    (atStep j).law.tr (((atStep j).A + (atStep j).P)^k)

namespace Ensemble
variable (F : Ensemble I R) (T : Model S)

def total (J : Finset I) := ∑ i ∈ J, F.P i

def add (J : Finset I) (x : I) (hx : x ∉ J) : Step R where
  law := F.law
  A := F.total J
  P := F.P x
  hA := by simp only [total, star_sum, F.symm]
  hP := F.symm x
  proj := F.proj x
  indep := F.indep J x hx

theorem enlarged (J : Finset I) (x : I) (hx : x ∉ J) :
    F.total (insert x J) = F.total J + F.P x := by
  rw [total, sum_insert hx, total, add_comm]

def gap (J : Finset I) (k : ℕ) :=
  F.law.tr (F.total J ^ k) - (T.atStep J.card).m k

def Good (p : ℕ) : Prop :=
  ∀ (J : Finset I) (x : I) (hx : x ∉ J), (F.add J x hx).Accurate p

def Weights : Prop :=
  ∀ (J : Finset I) x, x ∉ J → F.law.tr (F.P x) = (T.atStep J.card).w

omit [DecidableEq I] in
@[simp] theorem start_gap (k : ℕ) : F.gap T ∅ k = 0 := by
  rw [gap, card_empty, T.start, total, sum_empty]
  split
  · rename_i h
    rw [h,pow_zero,F.law.normalized,sub_self]
  · rename_i h
    rw [zero_pow h,map_zero,sub_self]

omit [DecidableEq I] in
@[simp] theorem gap_zero (J : Finset I) : F.gap T J 0 = 0 := by
  simp [gap, F.law.normalized]

variable [StarModule ℝ R]

theorem add_gap {p : ℕ} (ha : F.Good p) (hw : F.Weights T)
    (J : Finset I) (x : I) (hx : x ∉ J)
    (he : ∀ k ≤ 2*p+1, F.gap T J k = 0) (k : ℕ) (hk : k ≤ 2*p+1) :
    F.gap T (insert x J) (k+1) =
      F.gap T J (k+1) + if k=2*p+1 then (p+1:ℝ)*(F.add J x hx).error p else 0 := by
  rw [gap, F.enlarged J x hx,card_insert_of_notMem hx,T.transfer]
  exact (F.add J x hx).compare_increment _ (ha J x hx) (T.scalar J.card)
    (hw J x hx) (fun i hi => sub_eq_zero.mp (he i hi)) k hk

theorem before {p : ℕ} (ha : F.Good p) (hw : F.Weights T)
    (J : Finset I) : ∀ k ≤ 2*p+1, F.gap T J k = 0 := by
  induction J using Finset.induction_on with
  | empty => exact fun k _ => F.start_gap T k
  | @insert x J hx ih =>
    intro k hk
    cases k with
    | zero => exact F.gap_zero T _
    | succ k =>
      rw [F.add_gap T ha hw J x hx ih k (by omega), ite_eq_right (by omega), add_zero]
      exact ih _ hk

theorem at_order {p : ℕ} (ha : F.Good p) (hw : F.Weights T)
    (J : Finset I) (x : I) (hx : x ∉ J) :
    F.gap T (insert x J) (2*p+2) =
      F.gap T J (2*p+2) + (p+1:ℝ)*(F.add J x hx).error p := by
  rw [F.add_gap T ha hw J x hx (F.before T ha hw J) (2*p+1) le_rfl, ite_eq_left rfl]

theorem gap_mono {p : ℕ} (ha : F.Good p) (hw : F.Weights T) :
    Monotone (fun J => F.gap T J (2*p+2)) := by
  have step (A B : Finset I) : F.gap T A (2*p+2) ≤ F.gap T (A ∪ B) (2*p+2) := by
    induction B using Finset.induction_on with
    | empty => simp
    | @insert x B _ ih =>
      rw [union_insert]
      by_cases hx : x ∈ A ∪ B
      · rw [insert_eq_of_mem hx]
        exact ih
      rw [F.at_order T ha hw (A ∪ B) x hx]
      exact ih.trans (le_add_of_nonneg_right
        (mul_nonneg (by positivity) ((F.add _ x hx).error_nonneg _)))
  intro A B h
  have hh := step A B
  rw [union_eq_right.mpr h] at hh
  exact hh

variable [Fintype I]

theorem recover_one {p : ℕ} (ha : F.Good p) (hw : F.Weights T)
    (equal : F.gap T univ (2*p+2) = 0) : F.Good (p+1) := by
  have zeros (J : Finset I) : F.gap T J (2*p+2) = 0 := by
    have mono := F.gap_mono T ha hw
    exact le_antisymm ((mono (show J ≤ univ from subset_univ _)).trans_eq equal)
      ((F.start_gap T _).symm.trans_le (mono (show ∅ ≤ J from empty_subset _)))
  intro J x hx k hk
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h|rfl
  · exact ha J x hx k h
  · have e := F.at_order T ha hw J x hx
    rw [zeros,zeros,zero_add,eq_comm] at e
    exact (Step.error_zero _).mp ((mul_eq_zero.mp e).resolve_left (by positivity))

theorem recover (hw : F.Weights T) (r : ℕ)
    (equal : ∀ p < r, F.gap T univ (2*p+2) = 0) : F.Good r := by
  induction r with
  | zero =>
    intro J x hx k hk
    omega
  | succ p ih =>
    exact F.recover_one T (ih fun k hk => equal k (by omega)) hw (equal p (by omega))

end Ensemble
end Unbiased
