import Unbiased.SpecMoments
import Unbiased.Ensemble

/-! An exact reference matrix. Adding the projection onto the constant
vector takes the diagonal characteristic polynomial p to p − p'/n. -/
noncomputable section
open Finset Matrix Polynomial
namespace Unbiased

def flat (D : Type*) [Fintype D] : Mat D := flatMatrix D (freq D : ℂ)
theorem flat_apply {D : Type*} [Fintype D] (i j : D) : flat D i j = (freq D : ℂ) := rfl

variable {D : Type*} [Fintype D] [DecidableEq D]

omit [Fintype D] in
theorem diag_star (v : D → ℝ) : (asDiag v).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  by_cases h : i = j
  · subst j
    simp [asDiag,Complex.star_def]
  · simp [asDiag,diagonal_apply_ne _ h,diagonal_apply_ne _ (Ne.symm h)]

omit [DecidableEq D] in
theorem flat_star : (flat D).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [flat_apply,Complex.star_def,Complex.conj_ofReal]

theorem asDiag_trace (v : D → ℝ) (k : ℕ) :
    trace (asDiag v ^ k) = ((∑ i, (v i)^k : ℝ) : ℂ) := by
  simp only [asDiag, diagonal_pow,trace_diagonal,Pi.pow_apply,Complex.ofReal_sum,Complex.ofReal_pow]

variable [Nonempty D]

theorem compress_flat (v : D → ℝ) (k : ℕ) :
    flat D * asDiag v ^ k * flat D = (normalized D).tr (asDiag v ^ k) • flat D := by
  rw [normalized_apply,asDiag_trace, Complex.ofReal_re,asDiag,diagonal_pow]
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply,Matrix.smul_apply,Complex.real_smul]
  simp only [flat_apply,mul_diagonal,Pi.pow_apply,Complex.ofReal_mul,
    Complex.ofReal_sum,Complex.ofReal_pow]
  rw [Finset.mul_sum,Finset.sum_mul]

omit [DecidableEq D] in
theorem flat_sq : flat D * flat D = flat D := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply,flat_apply,sum_const,card_univ,nsmul_eq_mul,← mul_assoc]
  have e : (Fintype.card D : ℂ) * (freq D : ℂ) = 1 := by
    rw [mul_comm]
    exact_mod_cast freq_size D
  rw [e,one_mul]

theorem flat_mass : (normalized D).tr (flat D) = freq D := by
  rw [normalized_apply]
  have e : trace (flat D) = 1 := by
    simp only [trace,diag_apply, flat_apply,sum_const,card_univ,nsmul_eq_mul]
    rw [mul_comm]
    exact_mod_cast freq_size D
  rw [e,Complex.one_re,mul_one]

def reference (v : D → ℝ) : Step (Mat D) where
  law := normalized D
  A := asDiag v
  P := flat D
  hA := (diag_star v).eq
  hP := flat_star.eq
  proj := flat_sq
  indep := by
    intro k
    calc
      _ = (normalized D).tr (flat D * asDiag v ^ k * flat D) := by
        rw [(normalized D).cyclic _ (flat D),← mul_assoc,flat_sq]
      _ = _ := by rw [compress_flat, map_smul,smul_eq_mul,mul_comm]

theorem reference_scalar (v : D → ℝ) : (reference v).Scalar :=
  fun k => compress_flat v k

end Unbiased
