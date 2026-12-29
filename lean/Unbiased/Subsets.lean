import Unbiased.Words
import Unbiased.Tracial

/-! A finite, ordered-product convolution. Summing first over the head
of the word gives the recursion below. -/
noncomputable section
namespace Unbiased
open Finset
variable {I R : Type*} [DecidableEq I] [Ring R]

theorem restrict_subsets (J : Finset I) (x : I) (hx : x ∈ J)
    (f : Finset I → R) :
    (∑ T ∈ J.powerset, if x ∈ T then f (T.erase x) else 0) =
      ∑ T ∈ (J.erase x).powerset, f T := by
  have aux (A : Finset I) (ha : x ∉ A) :
      (∑ T ∈ (insert x A).powerset, if x ∈ T then f (T.erase x) else 0) =
        ∑ T ∈ A.powerset, f T := by
    rw [sum_powerset_insert ha]
    have z : ∀ T ∈ A.powerset, x ∉ T := fun _ h => notMem_mono (mem_powerset.mp h) ha
    rw [sum_eq_zero (fun T h => ite_eq_right (z T h)), zero_add]
    refine sum_congr rfl fun T h => ?_
    rw [ite_eq_left (mem_insert_self _ _),erase_insert (z T h)]
  simpa only [insert_erase hx] using aux (J.erase x) (notMem_erase _ _)

theorem sum_extensions (J : Finset I) (f : I → Finset I → R) :
    (∑ T ∈ J.powerset, ∑ x ∈ T, f x (T.erase x)) =
    ∑ x ∈ J, ∑ T ∈ (J.erase x).powerset, f x T := by
  have one (T : Finset I) (h : T ∈ J.powerset) :
      (∑ x ∈ T, f x (T.erase x)) =
      ∑ x ∈ J, if x ∈ T then f x (T.erase x) else 0 := by
    rw [← sum_filter]
    congr 1
    ext x
    exact (mem_filter.trans ⟨And.right,fun hx => ⟨mem_powerset.mp h hx,hx⟩⟩).symm
  rw [sum_congr rfl one,sum_comm]
  exact sum_congr rfl fun x hx => restrict_subsets J x hx (f x)

def conv (P : I → R) (F : Finset I → R) (S : Finset I) : R :=
  ∑ T ∈ S.powerset, W P T * F (S \ T)

theorem conv_rec (P : I → R) (F : Finset I → R) (S : Finset I) :
    conv P F S = F S + ∑ x ∈ S, P x * conv P F (S.erase x) := by
  let g (x : I) (T : Finset I) := P x * (W P T * F (S.erase x \ T))
  have step (T : Finset I) : W P T * F (S \ T) =
      (if T = ∅ then F S else 0) + ∑ x ∈ T, g x (T.erase x) := by
    rcases T.eq_empty_or_nonempty with e|ne
    · simp [e]
    rw [ite_eq_right ne.ne_empty,zero_add,W_head P T ne,sum_mul]
    refine sum_congr rfl fun x hx => ?_
    have h : S.erase x \ T.erase x = S \ T := by
      ext y
      by_cases e : y = x
      · simp [e,hx]
      · simp [e]
    simp only [g,h,mul_assoc]
  unfold conv
  rw [sum_congr rfl (fun T _ => step T),sum_add_distrib,sum_extensions]
  simp only [g,← mul_sum,sum_ite_eq',empty_mem_powerset,ite_true]

theorem conv_unique (P : I → R) (F G : Finset I → R) (J : Finset I)
    (rec : ∀ S ⊆ J, G S = F S + ∑ x ∈ S, P x * G (S.erase x)) :
    G J = conv P F J := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    rw [rec _ Subset.rfl,conv_rec]
    refine congrArg (F J + ·) (sum_congr rfl fun x hx => ?_)
    rw [ih _ (erase_ssubset hx)
      (fun S hs => rec S (hs.trans (erase_subset _ _)))]

end Unbiased
