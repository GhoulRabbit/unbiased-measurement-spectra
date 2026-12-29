import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card

/-! Group the noncommutative expansion by exact support. -/
noncomputable section
namespace Unbiased
open Finset
variable {I R : Type*} [DecidableEq I] [Ring R]

def block (P : I → R) : ℕ → Finset I → R
  | 0, J => if J = ∅ then 1 else 0
  | k+1, J => ∑ x ∈ J, P x * (block P k J + block P k (J.erase x))

/-- The sum of all products using every setting exactly once. -/
def W (P : I → R) (J : Finset I) : R := block P J.card J

theorem pair_subsets (f : Finset I → R) (J : Finset I) (x : I) (hx : x ∈ J) :
    (∑ T ∈ J.powerset, if x ∈ T then f T + f (T.erase x) else 0) =
    ∑ T ∈ J.powerset, f T := by
  have step (A : Finset I) (ha : x ∉ A) :
      (∑ T ∈ (insert x A).powerset, if x ∈ T then f T + f (T.erase x) else 0) =
        ∑ T ∈ (insert x A).powerset, f T := by
    rw [sum_powerset_insert ha, sum_powerset_insert ha]
    have z : ∀ T ∈ A.powerset, x ∉ T := fun _ h => notMem_mono (mem_powerset.mp h) ha
    rw [sum_eq_zero (fun T h => ite_eq_right (z T h)), zero_add, add_comm, ← sum_add_distrib]
    refine sum_congr rfl fun T h => ?_
    rw [ite_eq_left (mem_insert_self _ _), erase_insert (z T h)]
  simpa only [insert_erase hx] using step (J.erase x) (notMem_erase _ _)

theorem split_words (P : I → R) (J : Finset I) (k : ℕ) :
    (∑ x ∈ J, P x)^k = ∑ T ∈ J.powerset, block P k T := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    rw [pow_succ',ih, sum_mul]
    have one (T : Finset I) (ht : T ∈ J.powerset) : block P (k+1) T =
        ∑ x ∈ J, P x * (if x ∈ T then block P k T + block P k (T.erase x) else 0) := by
      rw [block]
      have u : J.filter (fun x => x ∈ T) = T := by
        ext x
        exact mem_filter.trans ⟨And.right,fun hx => ⟨mem_powerset.mp ht hx,hx⟩⟩
      calc
        _ = ∑ x ∈ J.filter (fun x => x ∈ T), P x * (block P k T + block P k (T.erase x)) := by rw [u]
        _ = _ := by
          rw [sum_filter]
          exact sum_congr rfl fun x _ => by split <;> simp
    rw [sum_congr rfl one,sum_comm (s := J.powerset) (t := J)]
    refine sum_congr rfl fun x hx => ?_
    rw [← mul_sum, pair_subsets (block P k) J x hx]

theorem short_zero (P : I → R) (k : ℕ) (J : Finset I) (h : k < J.card) :
    block P k J = 0 := by
  induction k generalizing J with
  | zero =>
    rw [block,ite_eq_right (by intro e; simp [e] at h)]
  | succ k ih =>
    rw [block]
    refine sum_eq_zero fun x hx => ?_
    rw [ih J (by omega), ih (J.erase x) (by rw [card_erase_of_mem hx]; omega), add_zero, mul_zero]

@[simp] theorem W_empty (P : I → R) : W P ∅ = 1 := by simp [W,block]

theorem W_head (P : I → R) (J : Finset I) (h : J.Nonempty) :
    W P J = ∑ x ∈ J, P x * W P (J.erase x) := by
  have hn := card_pos.mpr h
  have hc : J.card-1+1 = J.card := by omega
  unfold W
  conv => lhs; rw [← hc, block]
  refine sum_congr rfl fun x hx => ?_
  rw [short_zero P _ J (by omega),zero_add,card_erase_of_mem hx]

theorem transfer_block {G : Type*} [AddCommGroup G] (P : I → R) (m : ℕ)
    (L : R →+ G) (J : Finset I)
    (h : ∀ U ⊆ J, L ((∑ i ∈ U, P i)^m) = 0) : L (block P m J) = 0 := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    have hJ := h J Subset.rfl
    rw [split_words, map_sum, ← add_sum_erase _ _ (mem_powerset_self J)] at hJ
    have hz : ∑ T ∈ J.powerset.erase J, L (block P m T) = 0 := by
      refine sum_eq_zero fun T ht => ?_
      obtain ⟨hne,hs⟩ := mem_erase.mp ht
      have sub := mem_powerset.mp hs
      exact ih T (Finset.ssubset_iff_subset_ne.mpr ⟨sub,hne⟩) (fun U hu => h U (hu.trans sub))
    rwa [hz,add_zero] at hJ

end Unbiased
