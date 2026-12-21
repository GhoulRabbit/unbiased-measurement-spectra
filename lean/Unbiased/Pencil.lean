import Unbiased.Cancellation

/-! Homogeneous coefficients of the numerator for an arbitrary weighted
sum. The identity is finite, including in degrees greater than the
number of settings. -/
noncomputable section
namespace Unbiased
open Finset
variable {I R : Type*} [DecidableEq I] [Ring R] [Algebra ℝ R]

def weighted (P : I → R) (w : I → ℝ) (J : Finset I) := ∑ x ∈ J, w x • P x
def pick (w : I → ℝ) (m : ℕ) (T : Finset I) : ℝ :=
  if T.card = m then ∏ i ∈ T, w i else 0

def piece (P : I → R) (q : ℝ) (w : I → ℝ) (J : Finset I) (m : ℕ) : R :=
  ∑ T ∈ J.powerset, pick w m T • N P q T
def coeffD (q : ℝ) (w : I → ℝ) (J : Finset I) (m : ℕ) : ℝ :=
  ∑ T ∈ J.powerset, pick w m T * d q T.card

theorem piece_zero (P : I → R) (q : ℝ) (w : I → ℝ) (J : Finset I) :
    piece P q w J 0 = 1 := by
  rw [piece, sum_eq_single ∅]
  · simp [pick]
  · intro T _ hT
    simp [pick,hT]
  · simp

theorem pick_step (w : I → ℝ) (m : ℕ) (T : Finset I) (x : I) (hx : x ∈ T) :
    w x * pick w m (T.erase x) = pick w (m+1) T := by
  have iff : (T.erase x).card = m ↔ T.card = m+1 := by
    have := card_erase_add_one hx
    omega
  rw [pick,pick,if_congr iff rfl rfl]
  split
  · exact mul_prod_erase T w hx
  · exact mul_zero _

omit [Algebra ℝ R] in
theorem sum_omit (f : Finset I → R) (J : Finset I) (x : I) (hx : x ∈ J)
    (hz : ∀ T, x ∈ T → f T = 0) :
    ∑ T ∈ J.powerset, f T = ∑ T ∈ (J.erase x).powerset, f T := by
  conv => lhs; rw [← insert_erase hx, sum_powerset_insert (not_mem_erase x J)]
  rw [sum_eq_zero (fun T _ => hz (insert x T) (mem_insert_self _ _)),add_zero]

namespace Laws
variable {P : I → R} {q : ℝ} (h : Laws P q)
include h

theorem shift (w : I → ℝ) (J : Finset I) (m : ℕ) :
    weighted P w J * piece P q w J m =
      piece P q w J (m+1) - coeffD q w J (m+1) • (1:R) := by
  let g (x : I) (T : Finset I) := (w x * pick w m T) • (P x * N P q T)
  have by_head (x : I) (hx : x ∈ J) :
      (w x • P x) * piece P q w J m = ∑ T ∈ (J.erase x).powerset, g x T := by
    simp only [piece,mul_sum,smul_mul_assoc,mul_smul_comm,smul_smul]
    simp_rw [mul_comm (pick w m _) (w x)]
    exact sum_omit (g x) J x hx fun T ht => by simp only [g,h.interior x T ht,smul_zero]
  rw [weighted,sum_mul,sum_congr rfl by_head,← sum_extensions,piece,coeffD,sum_smul,
    ← sum_sub_distrib]
  refine sum_congr rfl fun T _ => ?_
  rw [N_step P q T,smul_add,smul_smul,add_sub_cancel_left,smul_sum]
  refine sum_congr rfl fun x hx => ?_
  simp only [g,pick_step w m T x hx]

end Laws
end Unbiased
