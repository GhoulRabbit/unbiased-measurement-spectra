import LiftProof.Exposure
/-! In degree two the supporting polynomial and the body are explicit. -/
noncomputable section
namespace Lift96
open Polynomial Finset
variable {k : ℕ}

def total (w : Vec k) : ℝ := ∑ i, w i
def squares (w : Vec k) : ℝ := ∑ i, w i ^ 2
def radial (u : Vec k) : Vec k := fun i => 2*u i - 1

theorem total_step (w : Vec (k+1)) : total w = total (drop w) + w (Fin.last k) :=
  Fin.sum_univ_castSucc _

theorem squares_step (w : Vec (k+1)) :
    squares w = squares (drop w) + w (Fin.last k)^2 := Fin.sum_univ_castSucc _

theorem squares_pos (w : Vec k) : 0 ≤ squares w :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem derivative_two (w : Vec k) (t : ℝ) :
    (derivative (rootPoly 2 w)).eval t = 2*t - total w := by
  rw [derivative_root 1,poly_one,eval_mul,eval_C,eval_sub,eval_X,eval_C]
  simp only [Pi.smul_apply,smul_eq_mul,← mul_sum,total,ratio,Nat.cast_one]
  ring

theorem quadratic (w : Vec k) (t : ℝ) :
    4 * (rootPoly 2 w).eval t = (2*t - total w)^2 - squares w := by
  induction k with
  | zero =>
    rw [rootPoly,eval_pow,eval_X]
    simp [total,squares]
    ring
  | succ k ih =>
    rw [rootPoly,eval_sub,eval_mul,eval_C,derivative_two,total_step,squares_step]
    norm_num
    linarith [ih (drop w)]

theorem largest_two (w : Vec k) :
    IsGreatest (RootSet 2 w) ((total w + Real.sqrt (squares w))/2) := by
  have he := Real.sq_sqrt (squares_pos w)
  constructor
  · change (rootPoly 2 w).eval _ = 0
    have h := quadratic w ((total w + Real.sqrt (squares w))/2)
    rw [show 2*((total w + Real.sqrt (squares w))/2)-total w =
       Real.sqrt (squares w) by ring] at h
    linarith
  · intro t ht
    have h := quadratic w t
    rw [show (rootPoly 2 w).eval t = 0 from ht] at h
    have hl : 2*t-total w ≤ Real.sqrt (squares w) := by
      apply Real.le_sqrt_of_sq_le
      linarith
    linarith

theorem radial_score (w u : Vec k) :
    score w (radial u) = 2 * score w u - total w := by
  simp only [score,total,radial,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem body_ball (u : Vec k) : u ∈ K 2 k ↔ squares (radial u) ≤ 1 := by
  constructor
  · intro hu
    let w := radial u
    have hs := (show Body 2 u from hu) w _ (largest_two w)
    have he : squares w = 2 * score w u - total w := by
      rw [← radial_score]
      simp [squares,score,w,pow_two]
    have hle : squares w ≤ Real.sqrt (squares w) := by linarith
    have e := Real.sq_sqrt (squares_pos w)
    change squares w ≤ 1
    nlinarith [sq_nonneg (1 - Real.sqrt (squares w))]
  · intro hu w t ht
    rw [ht.unique (largest_two w)]
    have he : score w (radial u) ≤ Real.sqrt (squares w) := by
      apply Real.le_sqrt_of_sq_le
      exact (sum_mul_sq_le_sq_mul_sq univ w (radial u)).trans (by
        simpa only [mul_one] using! mul_le_mul_of_nonneg_left hu (squares_pos w))
    rw [radial_score] at he
    linarith

end Lift96
