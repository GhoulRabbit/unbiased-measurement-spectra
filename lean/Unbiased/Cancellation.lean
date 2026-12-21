import Unbiased.Numerators

/-! The interior cancellation is the only step where repeated indices
could spoil multiaffinity. It follows by a second convolution. -/
noncomputable section
namespace Unbiased
open Finset
variable {I R : Type*} [DecidableEq I] [Ring R] [Algebra ℝ R]

def Laws (P : I → R) (q : ℝ) : Prop :=
  ∀ (x : I) (S : Finset I), x ∉ S → P x * W P S * P x = coef q S.card • P x

namespace Laws
variable {P : I → R} {q : ℝ} (h : Laws P q)
include h

theorem square (x : I) : P x * P x = P x := by
  simpa [coef] using h x ∅ (by simp)

theorem compress_N (x : I) (S : Finset I) (hx : x ∉ S) :
    P x * N P q S * P x = e q S.card • P x := by
  have eval : N (constantFamily I R q) q S = e q S.card • (1:R) :=
    congrFun (constant_N q) S
  calc
    _ = N (constantFamily I R q) q S * P x := by
      unfold N conv
      rw [mul_sum,sum_mul,sum_mul]
      refine sum_congr rfl fun T ht => ?_
      have eq := h x T (not_mem_mono (mem_powerset.mp ht) hx)
      rw [constant_W]
      simp only [coeffId,mul_smul_comm,mul_one,smul_mul_assoc,eq,one_mul]
    _ = _ := by rw [eval,smul_mul_assoc,one_mul]

theorem conv_inside (x : I) (F : Finset I → R) (S : Finset I) (hx : x ∉ S) :
    P x * conv P (fun T => P x * F T) S =
      P x * conv (constantFamily I R q) F S := by
  unfold conv
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun T ht => ?_
  rw [← mul_assoc,← mul_assoc,h x T (not_mem_mono (mem_powerset.mp ht) hx),constant_W]
  simp only [smul_mul_assoc,mul_smul_comm,one_mul]

theorem interior (x : I) (S : Finset I) (hx : x ∈ S) :
    P x * N P q S = 0 := by
  have eq := congrArg (P x * ·) (N_insert P q x (S.erase x) (not_mem_erase _ _))
  dsimp only at eq
  rw [insert_erase hx,mul_add,h.conv_inside x _ _ (not_mem_erase _ _),
    ← H_as_conv] at eq
  exact add_right_cancel (eq.trans (zero_add _).symm)

variable [StarRing R] (τ : State R)
theorem trace_N (mass : ∀ x, τ.tr (P x) = q) (S : Finset I) :
    τ.tr (N P q S) = e q S.card := by
  rw [N_step,map_add,map_smul,smul_eq_mul,τ.normalized,mul_one,map_sum,scalar_rec]
  refine congrArg (_ + ·) (sum_congr rfl fun y hy => ?_)
  calc
    _ = τ.tr (P y * N P q (S.erase y) * P y) := by
      rw [τ.cyclic _ (P y),← mul_assoc,h.square]
    _ = _ := by rw [h.compress_N y _ (not_mem_erase _ _),map_smul,smul_eq_mul,mass,mul_comm]

end Laws
end Unbiased
