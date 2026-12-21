import Unbiased.Equivalence

/-! Spectral rigidity. The unnormalized trace and complex power sums
give exactly the same test with the factor n/d as in the paper. -/
noncomputable section
namespace Unbiased
open Finset
variable {I L D : Type*} [Fintype I] [DecidableEq I]
  [Fintype L] [Nonempty L] [DecidableEq L]
  [Fintype D] [Nonempty D] [DecidableEq D]

omit [Nonempty D] in
theorem real_trace_power {A : Mat D} (h : A.IsHermitian) (m : ℕ) :
    (((A^m).trace.re:ℝ):ℂ) = (A^m).trace := by
  rw [(same_spectrum h).2 m,asDiag_trace,Complex.ofReal_re]

omit [Nonempty L] in
theorem real_target (L : Type*) [Fintype L] [DecidableEq L] (j m : ℕ) :
    ((powerSum (target (Fintype.card L) j) m).re:ℂ) =
       powerSum (target (Fintype.card L) j) m := by
  rw [← eigenList_charpoly L,powerSum_trace (diag_star _),real_trace_power (diag_star _)]

namespace Measurements
variable (M : Measurements I L D)

def ScalarTest (m : ℕ) : Prop :=
  (Fintype.card L:ℂ) / Fintype.card D *
    ((Fintype.card (I → L):ℂ)⁻¹ *
      ∑ a : I → L, ((∑ i, M.effect i (a i)) ^ m).trace) =
    powerSum (target (Fintype.card L) (Fintype.card I)) m

def ScalarTests : Prop := ∀ h : ℕ, 1 ≤ h → h ≤ Fintype.card I → M.ScalarTest (2*h)

theorem moment_iff (m : ℕ) : M.Moment m ↔ M.ScalarTest m := by
  have eq (a : I → L) :
      (((M.sumAt univ a)^m).trace.re:ℂ) = ((∑ i, M.effect i (a i)) ^ m).trace := by
    rw [real_trace_power (M.sum_hermitian _ _),sumAt_apply]
  rw [Moment,law,avg_apply,← Complex.ofReal_inj,ScalarTest]
  simp only [Pi.pow_apply,normalized_apply,Complex.ofReal_mul,Complex.ofReal_sum,
    eq,real_target L, freq,Complex.ofReal_inv,Complex.ofReal_natCast,← mul_sum]
  rw [← mul_right_inj' (show (Fintype.card L:ℂ) ≠ 0 by exact_mod_cast
    (Fintype.card_pos (α := L)).ne'),← mul_assoc _ (Fintype.card L:ℂ)⁻¹,
    mul_inv_cancel₀ (show (Fintype.card L:ℂ) ≠ 0 by exact_mod_cast
      (Fintype.card_pos (α := L)).ne'),one_mul,div_eq_mul_inv]
  unfold Labels
  apply iff_of_eq
  congr 1
  ring

theorem tests_iff : M.EvenTest (Fintype.card I) ↔ M.ScalarTests := by
  constructor
  · intro h j hj hu
    apply (M.moment_iff _).mp
    rw [show 2*j = 2*(j-1)+2 by omega]
    exact h (j-1) (by omega)
  · intro h j hj
    apply (M.moment_iff _).mpr
    rw [show 2*j+2 = 2*(j+1) by omega]
    exact h (j+1) (by omega) (by omega)

/-- The three characterizations of a k-fold unbiased tuple and the
full real weighted spectral conclusion, valid for every ordering of
every subtuple. The argument also allows a one-element outcome set. -/
theorem rigidity (hk : 2 ≤ Fintype.card I) :
    (M.Algebraic ↔ M.UniformSpectrum) ∧
    (M.UniformSpectrum ↔ M.ScalarTests) ∧
    (M.Algebraic → ∃ r : ℕ, M.EqualRank r ∧
      ∀ (a : Labels I L) (w : I → ℝ) (t : List I), t.Nodup →
        (∑ i ∈ t.toFinset, w i • M.effect i (a i)).charpoly =
          weightedTarget (Fintype.card L) w t ^ r) :=
  ⟨(M.criteria hk).1,(M.criteria hk).2.trans M.tests_iff,M.all_weights hk⟩

end Measurements
end Unbiased
