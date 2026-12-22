import LiftProof.Reindex
import LiftProof.ZeroTail
import Mathlib.Data.Fintype.EquivFin

/-! Arbitrary coordinate sections, including the sharp emptiness criterion. -/
noncomputable section
namespace Lift96
open Finset
variable {n k : ℕ}

def retained (J : Finset (Fin k)) : Fin (k - J.card) ≃ {i : Fin k // i ∉ J} :=
  (Fintype.equivFinOfCardEq (by
    have ha : Fintype.card {i : Fin k // i ∈ J} = J.card := Fintype.card_coe _
    have h := Fintype.card_congr (Equiv.sumCompl (fun i : Fin k => i ∈ J))
    rw [Fintype.card_sum,Fintype.card_fin,ha] at h
    omega)).symm

def arrange (J : Finset (Fin k)) : Fin (k-J.card + J.card) ≃ Fin k :=
  finSumFinEquiv.symm.trans
    (((Equiv.sumCongr (retained J) J.equivFin.symm).trans (Equiv.sumComm _ _)).trans
      (Equiv.sumCompl (fun i : Fin k => i ∈ J)))

theorem arrange_left (J : Finset (Fin k)) (i : Fin (k-J.card)) :
    arrange J (i.castAdd J.card) = (retained J i).val := by
  simp [arrange]

theorem arrange_right (J : Finset (Fin k)) (i : Fin J.card) :
    arrange J (i.natAdd (k-J.card)) = (J.equivFin.symm i).val := by
  simp [arrange]

def remaining (J : Finset (Fin k)) (u : Vec k) : Vec (k-J.card) :=
  fun i => u (retained J i).val

def sectionSet (n : ℕ) (J : Finset (Fin k)) : Set (Vec k) :=
  {u | Body n u ∧ ∀ i ∈ J, u i = 0}

theorem arrange_zeros (J : Finset (Fin k)) {u : Vec k} (hu : ∀ i ∈ J, u i = 0) :
    u ∘ arrange J = pad J.card (remaining J u) := by
  funext i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv (m := k-J.card) (n := J.card)).surjective i
  cases j with
  | inl j =>
    rw [finSumFinEquiv_apply_left,Function.comp_apply,arrange_left,pad_left]
    rfl
  | inr j =>
    rw [finSumFinEquiv_apply_right,Function.comp_apply,arrange_right,pad_right]
    exact hu _ (J.equivFin.symm j).property

theorem remaining_image (n : ℕ) (J : Finset (Fin k)) :
    remaining J '' sectionSet n J = {u | Body n (pad J.card u)} := by
  ext u
  constructor
  · rintro ⟨v,⟨hv,hz⟩,rfl⟩
    change Body n (pad J.card (remaining J v))
    rw [← arrange_zeros J hz]
    exact body_pull hv (arrange J)
  · intro hu
    let v := pad J.card u ∘ (arrange J).symm
    have eq (i) : v (arrange J i) = pad J.card u i := by simp [v]
    refine ⟨v,⟨body_pull (show Body n (pad J.card u) from hu) _,?_⟩,?_⟩
    · intro i hi
      let j := J.equivFin ⟨i,hi⟩
      have e : arrange J (j.natAdd (k - J.card)) = i := by rw [arrange_right]; simp [j]
      rw [← e,eq,pad_right]
    · funext i
      unfold remaining
      rw [← arrange_left,eq,pad_left]

/-- Identify the remaining coordinates with a rescaled body in degree n - |J|. -/
theorem coordinate_section (n : ℕ) (J : Finset (Fin k)) (h : J.card < n) :
    remaining J '' sectionSet n J =
      (fun v : Vec (k-J.card) => ((↑(n-J.card) : ℝ) / n) • v) '' {v | Body (n-J.card) v} := by
  haveI : NeZero (n-J.card) := ⟨by omega⟩
  rw [remaining_image]
  ext u
  have h0 := section_tail (n-J.card) J.card u
  unfold shrink at h0
  rw [Nat.sub_add_cancel h.le] at h0
  exact h0.trans (exists_congr fun _ => and_congr_right fun _ => eq_comm)

theorem section_nonempty (n : ℕ) [NeZero n] (J : Finset (Fin k)) :
    (sectionSet n J).Nonempty ↔ J.card < n := by
  constructor
  · rintro ⟨v,hv,hz⟩
    by_contra! hm
    have hh := body_pull hv (arrange J)
    rw [arrange_zeros J hz] at hh
    exact empty_tail _ _ (NeZero.pos _) hm _ hh
  · intro h
    haveI : NeZero (n-J.card) := ⟨by omega⟩
    obtain ⟨v,hv,_⟩ := root_support (n := n-J.card) (0 : Vec (k-J.card))
    rw [← Set.image_nonempty (f := remaining J),coordinate_section n J h]
    exact Set.Nonempty.image _ ⟨v,rec_test hv⟩

end Lift96
