import Unbiased.Subsets

/-! Two independent ordered-product sums commute when the two families
commute across the partition. No commutativity is used within a family. -/
noncomputable section
namespace Unbiased
open Finset
variable {I R : Type*} [DecidableEq I] [Ring R]

theorem exchange_heads (S : Finset I) (f : I → I → R) :
    (∑ x ∈ S, ∑ y ∈ S.erase x, f x y) =
    (∑ y ∈ S, ∑ x ∈ S.erase y, f x y) := by
  apply sum_comm'
  intro x y
  simp only [mem_erase]
  exact ⟨fun ⟨hx,hn,hy⟩ => ⟨⟨hn.symm,hx⟩,hy⟩,
    fun ⟨⟨hn,hx⟩,hy⟩ => ⟨hx,hn.symm,hy⟩⟩

theorem conv_exchange (P Q : I → R) (comm : ∀ i j, P i * Q j = Q j * P i)
    (F : Finset I → R) (J : Finset I) :
    conv P (conv Q F) J = conv Q (conv P F) J := by
  let H := conv P (conv Q F)
  apply conv_unique
  intro S hS
  clear hS
  change H S = conv P F S + ∑ y ∈ S, Q y * H (S.erase y)
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have hd (A : Finset I) : H A = conv Q F A + ∑ x ∈ A, P x * H (A.erase x) :=
      conv_rec _ _ _
    rw [hd S,conv_rec Q,conv_rec P F]
    have ex : (∑ x ∈ S, P x * H (S.erase x)) =
        (∑ x ∈ S, P x * conv P F (S.erase x)) +
          ∑ y ∈ S, Q y * ∑ x ∈ S.erase y, P x * H ((S.erase y).erase x) := by
      rw [sum_congr rfl (fun x hx => congrArg (P x * ·) (ih _ (erase_ssubset hx)))]
      simp only [mul_add,sum_add_distrib,mul_sum]
      congr 1
      rw [exchange_heads]
      refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
      rw [← mul_assoc,comm,mul_assoc,erase_right_comm]
    rw [ex,add_assoc (F S),add_assoc (F S),add_left_comm _ (∑ x ∈ S, P x * conv P F _)]
    congr 2
    rw [← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [← mul_add,← hd]

variable [Algebra ℝ R]
def constantFamily (I : Type*) (R : Type*) [Ring R] [Algebra ℝ R] (q : ℝ) :
    I → R := fun _ => q • 1

def coef (q : ℝ) (j : ℕ) : ℝ := j.factorial * q^j

theorem constant_W (q : ℝ) (S : Finset I) :
    W (constantFamily I R q) S = coef q S.card • (1:R) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e|ne
    · simp [e,coef]
    rw [W_head _ _ ne]
    have step (x : I) (hx : x ∈ S) :
        constantFamily I R q x * W (constantFamily I R q) (S.erase x) =
        (q * coef q (S.card-1)) • (1:R) := by
      rw [ih _ (erase_ssubset hx),card_erase_of_mem hx]
      simp only [constantFamily,smul_mul_assoc,one_mul,smul_smul]
    rw [sum_congr rfl step,sum_const,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
    congr 1
    obtain ⟨m,eq⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.mpr ne).ne'
    rw [eq,Nat.succ_sub_one,coef,coef,Nat.factorial_succ,Nat.cast_mul,pow_succ]
    ring

end Unbiased
