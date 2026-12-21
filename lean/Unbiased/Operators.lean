import Unbiased.UpdatePower
import Unbiased.Target

/-! An explicit ordered application of the differential operators. The
order is arbitrary. The reference matrices have size equal to the
outcome count. -/
noncomputable section
namespace Unbiased
open Polynomial

variable {I L : Type*}

def weightedTarget (n : ℕ) (w : I → ℝ) : List I → ℂ[X]
  | [] => X^n
  | i :: t => weightedTarget n w t - C ((w i:ℂ) / n) * derivative (weightedTarget n w t)

theorem all_ones (n : ℕ) (t : List I) :
    weightedTarget n (fun _ => 1) t = target n t.length := by
  induction t with
  | nil => rfl
  | cons i t ih => rw [weightedTarget,ih,List.length_cons,target,Complex.ofReal_one,one_div]

theorem order_free (n : ℕ) (w : I → ℝ) {s t : List I} (h : s.Perm t) :
    weightedTarget n w s = weightedTarget n w t := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [weightedTarget,weightedTarget,ih]
  | swap a b t =>
    simp only [weightedTarget,map_sub,derivative_C_mul]
    ring
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

variable [Fintype L] [DecidableEq L]

theorem scaled_hermitian (v : L → ℝ) (u : ℝ) :
    (asDiag v + u • flat L).IsHermitian := by
  change star (asDiag v + u • flat L) = _
  have hv : star (asDiag v) = asDiag v := (diag_star v).eq
  have hf : star (flat L) = flat L := flat_star.eq
  rw [star_add,hv,star_smul,star_trivial u,hf]

theorem scaled_det (v : L → ℝ) (u : ℝ) :
    (asDiag v + u • flat L).charpoly =
      (asDiag v).charpoly - C ((u:ℂ) / Fintype.card L) * derivative (asDiag v).charpoly := by
  have e0 : u • flat L = flatMatrix L ((u:ℂ) / Fintype.card L) := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.smul_apply,flat_apply,Complex.real_smul,flatMatrix,Matrix.of_apply,
      freq,Complex.ofReal_inv,Complex.ofReal_natCast,div_eq_mul_inv]
  rw [e0,asDiag,rank_one_step]

variable (L)
def refValues (w : I → ℝ) : List I → L → ℝ
  | [] => fun _ => 0
  | x :: t => (scaled_hermitian (refValues w t) (w x)).eigenvalues

theorem ref_char (w : I → ℝ) (t : List I) :
    (asDiag (refValues L w t)).charpoly = weightedTarget (Fintype.card L) w t := by
  induction t with
  | nil =>
    rw [asDiag,diag_polynomial]
    simp [refValues,weightedTarget]
  | cons x t ih =>
    rw [refValues,← (same_spectrum (scaled_hermitian _ _)).1,
      scaled_det,ih,weightedTarget]

variable [Nonempty L]
theorem ref_after (w : I → ℝ) (x : I) (t : List I) (k : ℕ) :
    (normalized L).tr ((asDiag (refValues L w t) + w x • flat L)^k) =
      (normalized L).tr (asDiag (refValues L w (x :: t))^k) := by
  rw [refValues,normalized_apply,normalized_apply,
    (same_spectrum (scaled_hermitian _ _)).2 k]

end Unbiased
