import LiftProof.Exact
import LiftProof.Penalty

/-! The section with one coordinate fixed to zero, obtained without a degree-dropping limit. -/
noncomputable section
namespace Lift96
open Finset
variable {n k : ℕ}

theorem score_extend_zero (w v : Vec k) (b : ℝ) :
    score (extend w b) (extend v 0) = score w v := by
  rw [score_step,drop_extend,drop_extend,extend_last,extend_last,mul_zero,add_zero]

theorem score_shift (w v : Vec k) (c : ℝ) : score w (c • v) = score (c • w) v := by
  apply sum_congr rfl
  intro i _
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

theorem suppression (n : ℕ) [NeZero n] (v : Vec k) :
    Body (n+1) (extend (ratio n • v) 0) ↔ Body n v := by
  constructor
  · intro h u y hy
    let w := (ratio n)⁻¹ • u
    have hc : ratio n • w = u := smul_inv_smul₀ (ratio_pos n).ne' _
    have hz : IsGreatest (RootSet n (ratio n • w)) y := by rwa [hc]
    by_contra! ht
    obtain ⟨b,hb⟩ := critical_approach hz ht
    obtain ⟨a,ha,_⟩ := exact_support (n := n+1) (extend w b)
    have he := h (extend w b) a ha
    rw [score_extend_zero,score_shift,hc] at he
    exact (not_lt_of_ge he) (hb a ha)
  · intro h u a ha
    let w := drop u
    have he : extend w (u (Fin.last k)) = u := extend_drop _
    have hu : IsGreatest (RootSet (n+1) (extend w (u (Fin.last k)))) a := by rwa [he]
    obtain ⟨y,hy,_⟩ := exact_support (n := n) (ratio n • w)
    calc
      score u (extend (ratio n • v) 0) = score w (ratio n • v) := by
        rw [score_step,drop_extend,extend_last,mul_zero,add_zero]
      _ = score (ratio n • w) v := score_shift _ _ _
      _ ≤ y := h _ _ hy
      _ ≤ a := critical_lower hy hu

theorem one_section (n : ℕ) [NeZero n] (u : Vec k) :
    Body (n+1) (extend u 0) ↔ ∃ v : Vec k, Body n v ∧ u = ratio n • v := by
  constructor
  · intro h
    have e := smul_inv_smul₀ (ratio_pos n).ne' u
    exact ⟨_,(suppression n _).mp (e.symm ▸ h : Body (n+1) (extend (ratio n • (ratio n)⁻¹ • u) 0)),e.symm⟩
  · rintro ⟨v,h,rfl⟩
    exact (suppression n _).mpr h

end Lift96
