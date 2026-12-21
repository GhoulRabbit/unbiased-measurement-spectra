import Unbiased.Arbitrary

/-! The three criteria and the weighted conclusion. The averaged
criterion here uses the normalized real trace. The unnormalized
complex form is derived in Rigidity. -/
noncomputable section
namespace Unbiased.Measurements
open Finset
variable {I L D : Type*} [Fintype I] [DecidableEq I]
  [Fintype L] [Nonempty L] [DecidableEq L]
  [Fintype D] [Nonempty D] [DecidableEq D] (M : Measurements I L D)

theorem algebraic_to_spectral (hk : 2 ≤ Fintype.card I)
    (h : M.Algebraic) : M.UniformSpectrum := by
  obtain ⟨r,hr⟩ := M.equal_ranks h hk
  refine ⟨M.algebraic_proj h,r,hr,?_⟩
  intro a
  have z := M.weighted_spectrum h hk hr.1 a (fun _ => 1)
    (univ : Finset I).toList (nodup_toList _)
  rw [all_ones,length_toList,card_univ,toList_toFinset] at z
  rw [sumAt_apply]
  simpa only [weighted,one_smul,chooseLabel] using z

theorem criteria (hk : 2 ≤ Fintype.card I) :
    (M.Algebraic ↔ M.UniformSpectrum) ∧
    (M.UniformSpectrum ↔ M.EvenTest (Fintype.card I)) := by
  exact ⟨⟨M.algebraic_to_spectral hk, fun hs => M.even_to_algebraic (M.spectral_to_even hs)⟩,
    ⟨M.spectral_to_even,fun he => M.algebraic_to_spectral hk (M.even_to_algebraic he)⟩⟩

theorem all_weights (hk : 2 ≤ Fintype.card I) (h : M.Algebraic) :
    ∃ r : ℕ, M.EqualRank r ∧ ∀ (a : Labels I L) (w : I → ℝ) (t : List I), t.Nodup →
      (∑ i ∈ t.toFinset, w i • M.effect i (a i)).charpoly =
        weightedTarget (Fintype.card L) w t ^ r := by
  obtain ⟨r,hr⟩ := M.equal_ranks h hk
  exact ⟨r,hr, M.weighted_spectrum h hk hr.1⟩

end Unbiased.Measurements
