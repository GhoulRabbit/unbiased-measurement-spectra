import Unbiased.Convolution
import Mathlib.Algebra.Module.BigOperators

/-! Coefficient identities for the two multiaffine numerators.
No division by a potentially zero falling factorial occurs. -/
noncomputable section
namespace Unbiased
open Finset

def d (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | m+1 => ((m:ℝ) * q - 1) * d q m

def e (q : ℝ) (m : ℕ) : ℝ := - d q (m+1)

@[simp] theorem e_zero (q : ℝ) : e q 0 = 1 := by simp [e,d]

theorem e_next (q : ℝ) (m : ℕ) :
    e q (m+1) = d q (m+1) + ((m:ℝ)+1) * q * e q m := by
  unfold e
  rw [d, Nat.cast_add,Nat.cast_one]
  ring

variable {I R : Type*} [DecidableEq I] [Ring R] [Algebra ℝ R]

def coeffId (I R : Type*) [Ring R] [Algebra ℝ R] (a : ℕ → ℝ) (S : Finset I) : R :=
  a S.card • 1

def N (P : I → R) (q : ℝ) := conv P (coeffId I R (d q))
def H (P : I → R) (q : ℝ) := conv P (coeffId I R (e q))

theorem scalar_rec (q : ℝ) (S : Finset I) :
    e q S.card = d q S.card + ∑ x ∈ S, q * e q (S.erase x).card := by
  rcases S.eq_empty_or_nonempty with h|ne
  · simp [h,d]
  rw [sum_congr rfl (fun x hx => congrArg (fun j => q * e q j) (card_erase_of_mem hx))]
  rw [sum_const,nsmul_eq_mul]
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.mpr ne).ne'
  rw [hm,Nat.succ_sub_one,e_next,Nat.cast_succ,mul_assoc]

theorem constant_N (q : ℝ) :
    N (constantFamily I R q) q = coeffId I R (e q) := by
  funext J
  symm
  apply conv_unique
  intro S _
  simp only [coeffId,constantFamily,smul_mul_assoc,one_mul,smul_smul,
    ← sum_smul,← add_smul,← scalar_rec]

theorem H_as_conv (P : I → R) (q : ℝ) :
    H P q = conv (constantFamily I R q) (N P q) := by
  funext J
  unfold H
  rw [← constant_N]
  exact conv_exchange _ _ (fun x y => by
    simp only [constantFamily,mul_smul_comm,smul_mul_assoc,mul_one,one_mul]) _ _

@[simp] theorem N_empty (P : I → R) (q : ℝ) : N P q ∅ = 1 := by
  simp [N,conv,coeffId,d]

theorem N_step (P : I → R) (q : ℝ) (S : Finset I) :
    N P q S = d q S.card • (1:R) + ∑ y ∈ S, P y * N P q (S.erase y) := conv_rec _ _ _

theorem H_step (P : I → R) (q : ℝ) (S : Finset I) :
    H P q S = e q S.card • (1:R) + ∑ y ∈ S, P y * H P q (S.erase y) := conv_rec _ _ _

theorem N_insert (P : I → R) (q : ℝ) (x : I) (S : Finset I) (hx : x ∉ S) :
    N P q (insert x S) + H P q S = conv P (fun A => P x * N P q A) S := by
  let V (T : Finset I) := N P q (insert x T) + H P q T
  change V S = _
  apply conv_unique
  intro T ht
  have hy := not_mem_mono ht hx
  have one (y : I) (h : y ∈ T) :
      P y * N P q ((insert x T).erase y) + P y * H P q (T.erase y) =
      P y * V (T.erase y) := by
    rw [erase_insert_of_ne (show x ≠ y from fun hxy => hy (hxy.symm ▸ h))]
    exact (mul_add _ _ _).symm
  dsimp only [V]
  rw [N_step P q (insert x T),H_step P q T,sum_insert hy,erase_insert hy,
    card_insert_of_not_mem hy,e,neg_smul]
  rw [← sum_congr rfl one]
  rw [sum_add_distrib]
  abel

end Unbiased
