import Unbiased.Recover

/-! The full spectral prescription implies all the moment equalities. -/
noncomputable section
namespace Unbiased
open Finset Polynomial
open scoped ComplexOrder

theorem powerSum_pow (p : ℂ[X]) (r m : ℕ) :
    powerSum (p^r) m = r * powerSum p m := by
  rw [powerSum,roots_pow,Multiset.map_nsmul,Multiset.sum_nsmul,nsmul_eq_mul,powerSum]

variable (D L : Type*) [Fintype D] [Nonempty D] [Fintype L] [Nonempty L]
theorem freq_scale {r : ℕ} (dim : Fintype.card D = r * Fintype.card L) :
    freq D * (r : ℝ) = freq L := by
  apply mul_right_cancel₀ (show (Fintype.card L:ℝ) ≠ 0 by positivity)
  rw [mul_assoc,← Nat.cast_mul,← dim,freq_size,freq_size]

namespace Measurements
variable {D L} {I : Type*} [Fintype I] [DecidableEq I] [DecidableEq D]
  (M : Measurements I L D)

def EqualRank (r : ℕ) : Prop := Fintype.card D = r * Fintype.card L ∧
  ∀ x a, (M.effect x a).rank = r

def UniformSpectrum : Prop :=
  M.Projective ∧ ∃ r : ℕ, M.EqualRank r ∧
    ∀ a, (M.sumAt univ a).charpoly = target (Fintype.card L) (Fintype.card I) ^ r

omit [Fintype I] [Nonempty L] [Nonempty D] [DecidableEq I] in
theorem sum_hermitian (J : Finset I) (a : Labels I L) : (M.sumAt J a).IsHermitian := by
  rw [sumAt_apply]
  change star (∑ x ∈ J, M.effect x (a x)) = _
  rw [star_sum]
  exact sum_congr rfl fun x _ => (M.positive x (a x)).isHermitian.eq

theorem spectral_moments (h : M.UniformSpectrum) (m : ℕ) : M.Moment m := by
  obtain ⟨_,r,hr,hs⟩ := h
  have one (a : Labels I L) :
      (normalized D).tr ((M.sumAt univ a)^m) =
        freq L * (powerSum (target (Fintype.card L) (Fintype.card I)) m).re := by
    rw [normalized_apply,← powerSum_trace (M.sum_hermitian _ _),hs,powerSum_pow,
      Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,
      ← mul_assoc,freq_scale _ _ hr.1]
  rw [Moment, law,avg_apply]
  simp only [Pi.pow_apply, one, sum_const, card_univ, nsmul_eq_mul,← mul_assoc,
    freq_size,one_mul]

theorem spectral_to_even (h : M.UniformSpectrum) : M.EvenTest (Fintype.card I) :=
  fun _ _ => M.spectral_moments h _

end Measurements
end Unbiased
