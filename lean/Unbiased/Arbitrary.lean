import Unbiased.Operators
import Unbiased.FromTraces
import Unbiased.OutcomeRanks

/-! The cyclic criterion determines the characteristic polynomial of
every real weighted sum, on every subtuple. -/
noncomputable section
namespace Unbiased
open Finset
open scoped ComplexOrder
variable {I L D : Type*} [DecidableEq I] [Fintype L] [Nonempty L] [DecidableEq L]
  [Fintype D] [Nonempty D] [DecidableEq D]

theorem Laws.real_moments {P : I → Mat D} (h : Laws P (freq L))
    (mass : ∀ x, (normalized D).tr (P x) = freq L) (w : I → ℝ)
    (t : List I) (distinct : t.Nodup) (k : ℕ) :
    (normalized D).tr (weighted P w t.toFinset ^ k) =
    (normalized L).tr (asDiag (refValues L w t) ^ k) := by
  induction t generalizing k with
  | nil =>
    have hz : asDiag (refValues L w ([] : List I)) = 0 := by
      apply Matrix.ext
      intro i j
      simp [asDiag,refValues,Matrix.diagonal_apply]
    rw [hz,weighted,List.toFinset_nil,sum_empty]
    by_cases hk : k = 0
    · rw [hk,pow_zero,pow_zero,(normalized D).normalized,(normalized L).normalized]
    · rw [zero_pow hk,zero_pow hk,map_zero,map_zero]
  | cons x t ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp distinct
    have hx : x ∉ t.toFinset := by simpa using out
    have change_sum : weighted P w (x :: t).toFinset =
        weighted P w t.toFinset + w x • P x := by
      rw [weighted,List.toFinset_cons,sum_insert hx,add_comm,weighted]
    rw [change_sum,← ref_after]
    exact compare_update _ _ _ _ _ _ (h.square x) flat_sq
      (h.external_power _ mass w _ x hx) (compress_flat _)
      ((mass x).trans flat_mass.symm) (ih nd) _ _

namespace Measurements
variable [Fintype I] (M : Measurements I L D)

omit [DecidableEq L] [Nonempty D] in
theorem selected_laws (h : M.Algebraic) (a : Labels I L) :
    Laws (chooseLabel M.effect a) (freq L) := by
  intro x S hx
  rw [coef,freq,inv_pow,← div_eq_mul_inv]
  exact M.hereditary h S x hx a

omit [DecidableEq L] [Nonempty L] [Fintype I] [Nonempty D] [DecidableEq I] in
theorem weighted_hermitian (a : Labels I L) (w : I → ℝ) (J : Finset I) :
    (weighted (chooseLabel M.effect a) w J).IsHermitian := by
  change star (weighted _ _ _) = _
  rw [weighted,star_sum]
  refine sum_congr rfl fun x _ => ?_
  have he : star (chooseLabel M.effect a x) = chooseLabel M.effect a x :=
    (M.positive x _).isHermitian.eq
  rw [star_smul,star_trivial (w x),he]

theorem weighted_spectrum (h : M.Algebraic) (hk : 2 ≤ Fintype.card I)
    {r : ℕ} (dim : Fintype.card D = r * Fintype.card L)
    (a : Labels I L) (w : I → ℝ) (t : List I) (nd : t.Nodup) :
    (weighted (chooseLabel M.effect a) w t.toFinset).charpoly =
      weightedTarget (Fintype.card L) w t ^ r := by
  have mass (x : I) : (normalized D).tr (chooseLabel M.effect a x) = freq L :=
    M.trace_outcome h hk x (a x)
  rw [← ref_char L]
  exact from_traces (M.weighted_hermitian a _ _) _ dim
    ((M.selected_laws h a).real_moments mass w t nd)

end Measurements
end Unbiased
