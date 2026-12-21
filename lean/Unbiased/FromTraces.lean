import Unbiased.Identify
import Unbiased.FromSpectrum

/-! Normalized trace identities imply the spectral formula with the
actual rank multiplicity. -/
noncomputable section
namespace Unbiased

variable {D L : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype L] [DecidableEq L] [Nonempty L]

theorem from_traces {A : Mat D} (h : A.IsHermitian) (v : L → ℝ)
    {r : ℕ} (dim : Fintype.card D = r * Fintype.card L)
    (equal : ∀ m : ℕ, (normalized D).tr (A^m) = (normalized L).tr (asDiag v ^ m)) :
    A.charpoly = (asDiag v).charpoly ^ r := by
  rw [(same_spectrum h).1]
  apply match_char
  intro m
  have eq := equal m
  rw [normalized_apply,normalized_apply,(same_spectrum h).2,asDiag_trace,asDiag_trace,
    Complex.ofReal_re,Complex.ofReal_re,← freq_scale D L dim,mul_assoc] at eq
  exact mul_left_cancel₀ (freq_pos D).ne' eq

end Unbiased
