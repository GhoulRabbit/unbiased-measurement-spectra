import Unbiased.Exterior
import Unbiased.Flat

/-! Adding a weighted projection with scalar exterior compressions.
The mixed moments satisfy a triangular recursion. -/
noncomputable section
namespace Unbiased
open Finset

variable {R S : Type*} [Ring R] [Algebra ℝ R] [StarRing R]
  [Ring S] [Algebra ℝ S] [StarRing S]
namespace State
variable (τ : State R) (P A : R)

def mixed (u : ℝ) (i j : ℕ) := τ.tr (P * (A + u • P)^i * A^j)

theorem mixed_zero (sq : P*P=P) (ext : ∀ k : ℕ, P * A^k * P = τ.tr (A^k) • P)
    (u : ℝ) (j : ℕ) :
    τ.mixed P A u 0 j = τ.tr P * τ.tr (A^j) := by
  rw [mixed,pow_zero,mul_one]
  calc
    _ = τ.tr (P * A^j * P) := by rw [τ.cyclic _ P,← mul_assoc,sq]
    _ = _ := by rw [ext,map_smul,smul_eq_mul,mul_comm]

theorem mixed_succ (ext : ∀ k : ℕ, P * A^k * P = τ.tr (A^k) • P)
    (u : ℝ) (i j : ℕ) :
    τ.mixed P A u (i+1) j =
      τ.mixed P A u i (j+1) + u * τ.mixed P A u i 0 * τ.tr (A^j) := by
  unfold mixed
  rw [pow_succ (A+_),pow_succ' A j,mul_add,mul_add,add_mul,map_add,pow_zero,mul_one]
  congr 1
  · simp only [mul_assoc]
  · rw [mul_smul_comm, mul_smul_comm,smul_mul_assoc,map_smul,smul_eq_mul]
    rw [mul_assoc,τ.cyclic P,mul_assoc,mul_assoc,← mul_assoc P (A^j) P,ext,
      mul_smul_comm,map_smul,smul_eq_mul,τ.cyclic _ P]
    ring

theorem update_trace (u : ℝ) (k : ℕ) :
    τ.tr ((A + u • P)^(k+1)) =
      τ.tr (A^(k+1)) + u * ∑ i ∈ range (k+1), τ.mixed P A u i (k-i) := by
  rw [← sub_eq_iff_eq_add',← map_sub,Step.telescoping,map_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [add_sub_cancel_left,mul_smul_comm,smul_mul_assoc,map_smul,smul_eq_mul,
    mul_assoc,τ.cyclic]
  rfl

end State

theorem compare_update (τ : State R) (ν : State S) (P A : R) (Q B : S)
    (sq : P*P=P) (sq' : Q*Q=Q)
    (ext : ∀ k : ℕ, P * A^k * P = τ.tr (A^k) • P)
    (ext' : ∀ k : ℕ, Q * B^k * Q = ν.tr (B^k) • Q)
    (mass : τ.tr P = ν.tr Q)
    (mom : ∀ k : ℕ, τ.tr (A^k) = ν.tr (B^k)) (u : ℝ) (m : ℕ) :
    τ.tr ((A+u • P)^m) = ν.tr ((B+u • Q)^m) := by
  have eq (i j : ℕ) : τ.mixed P A u i j = ν.mixed Q B u i j := by
    induction i generalizing j with
    | zero => rw [τ.mixed_zero _ _ sq ext,ν.mixed_zero _ _ sq' ext',mass,mom]
    | succ i ih => rw [τ.mixed_succ _ _ ext,ν.mixed_succ _ _ ext',ih,ih,mom]
  cases m with
  | zero => rw [pow_zero,pow_zero,τ.normalized,ν.normalized]
  | succ k => simp only [State.update_trace,eq,mom]

end Unbiased
