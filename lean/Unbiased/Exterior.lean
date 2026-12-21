import Unbiased.Pencil

/-! Compression to an exterior projection agrees with the scalar trace
for every real linear combination of the other settings. -/
noncomputable section
namespace Unbiased
open Finset
variable {I R : Type*} [DecidableEq I] [Ring R] [Algebra ℝ R] [StarRing R]

def deviation (τ : State R) (p : R) : R →ₗ[ℝ] R where
  toFun A := p * A * p - τ.tr A • p
  map_add' := by
    intro A B
    simp only [mul_add,add_mul,map_add,add_smul]
    abel
  map_smul' := by
    intro a A
    simp only [mul_smul_comm,smul_mul_assoc,map_smul,smul_eq_mul,
      smul_sub,smul_smul,RingHom.id_apply]

namespace Laws
variable {P : I → R} {q : ℝ} (h : Laws P q) (τ : State R)
include h

theorem dev_piece (mass : ∀ i, τ.tr (P i) = q) (w : I → ℝ)
    (J : Finset I) (x : I) (hx : x ∉ J) (m : ℕ) :
    deviation τ (P x) (piece P q w J m) = 0 := by
  rw [piece,map_sum]
  refine sum_eq_zero fun T ht => ?_
  rw [map_smul]
  have eq : deviation τ (P x) (N P q T) = 0 := sub_eq_zero.mpr
    ((h.compress_N x T (not_mem_mono (mem_powerset.mp ht) hx)).trans
      (congrArg (· • P x) (h.trace_N τ mass T).symm))
  rw [eq,smul_zero]

theorem power_dev (mass : ∀ i, τ.tr (P i) = q) (w : I → ℝ)
    (J : Finset I) (x : I) (hx : x ∉ J) (k m : ℕ) :
    deviation τ (P x) (weighted P w J ^ k * piece P q w J m) = 0 := by
  induction k generalizing m with
  | zero => rw [pow_zero,one_mul,h.dev_piece τ mass w J x hx]
  | succ k ih =>
    have low := ih 0
    rw [piece_zero,mul_one] at low
    rw [pow_succ, mul_assoc, h.shift, mul_sub, mul_smul_comm, mul_one,
      map_sub, ih, map_smul, low, smul_zero, sub_zero]

theorem external_power (mass : ∀ i, τ.tr (P i) = q) (w : I → ℝ)
    (J : Finset I) (x : I) (hx : x ∉ J) (k : ℕ) :
    P x * weighted P w J ^ k * P x = τ.tr (weighted P w J ^ k) • P x := by
  have e0 := h.power_dev τ mass w J x hx k 0
  rw [piece_zero,mul_one] at e0
  exact sub_eq_zero.mp e0

end Laws
end Unbiased
