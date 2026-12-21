import Unbiased.Average
import Unbiased.Target

/-! A normalized POVM and the second-order discrepancy. -/
noncomputable section
namespace Unbiased
open Finset Matrix
open scoped ComplexOrder

structure Measurements (I L D : Type*) [Fintype L] [DecidableEq D] [Fintype D] where
  effect : I → L → Mat D
  positive : ∀ x a, (effect x a).PosSemidef
  complete : ∀ x, ∑ a, effect x a = 1

namespace Measurements
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [Nonempty L]
  [Fintype D] [DecidableEq D] [Nonempty D]
  (M : Measurements I L D)

abbrev op (x : I) := selected M.effect x
def sumAt (J : Finset I) : Labels I L → Mat D := ∑ x ∈ J, M.op x
abbrev law (I L D : Type*) [Fintype I] [DecidableEq I] [Fintype L] [Nonempty L]
    [Fintype D] [DecidableEq D] [Nonempty D] :=
  average (Labels I L) (normalized D)

omit [Fintype I] [DecidableEq I] [Nonempty L] [Nonempty D] in
theorem sumAt_apply (J : Finset I) (a : Labels I L) :
    M.sumAt J a = ∑ x ∈ J, M.effect x (a x) := by
  simp only [sumAt,Finset.sum_apply,op,selected]

omit [Fintype I] [DecidableEq I] [Nonempty L] [Nonempty D] in
theorem hermitian (x : I) : star (M.op x) = M.op x := by
  funext a
  exact (M.positive x (a x)).isHermitian.eq

omit [Fintype I] [Nonempty L] [Nonempty D] in
theorem unchanged (J : Finset I) (x : I) (hx : x ∉ J) (a : Labels I L) (b : L) :
    M.sumAt J (Function.update a x b) = M.sumAt J a := by
  rw [sumAt_apply,sumAt_apply]
  refine sum_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (show i ≠ x from fun e => hx (e ▸ hi))]

theorem mass (x : I) : (law I L D).tr (M.op x) = freq L := by
  have e := remove_factor (normalized D) M.effect M.complete x 1 (by intros; rfl)
  rw [mul_one,(average _ _).normalized,mul_one] at e
  exact e

theorem independence (J : Finset I) (x : I) (hx : x ∉ J) (k : ℕ) :
    (law I L D).tr (M.op x * M.sumAt J ^ k) =
    freq L * (law I L D).tr (M.sumAt J ^ k) := by
  exact remove_factor _ _ M.complete _ _ fun a b => by
    simp only [Pi.pow_apply,M.unchanged J x hx]

theorem first (J : Finset I) :
    (law I L D).tr (M.sumAt J) = J.card * freq L := by
  rw [sumAt,map_sum]
  simp only [M.mass,sum_const,nsmul_eq_mul]

def deficit (x : I) : ℝ := freq L - (law I L D).tr (M.op x ^ 2)

omit [Fintype I] [Nonempty L] [Nonempty D] in
theorem enlarge (J : Finset I) (x : I) (hx : x ∉ J) :
    M.sumAt (insert x J) = M.sumAt J + M.op x := by
  rw [sumAt,sum_insert hx,sumAt,add_comm]

theorem second (J : Finset I) (x : I) (hx : x ∉ J) :
    (law I L D).tr (M.sumAt (insert x J) ^ 2) =
      (law I L D).tr (M.sumAt J ^ 2) + 2 * freq L * (J.card * freq L) +
        freq L - M.deficit x := by
  have e := M.independence J x hx 1
  rw [pow_one,M.first] at e
  rw [M.enlarge J x hx,pow_two,mul_add,add_mul,add_mul,map_add,map_add,map_add,
    (law I L D).cyclic (M.sumAt J) (M.op x),e,deficit,pow_two,pow_two]
  ring

end Measurements
end Unbiased
