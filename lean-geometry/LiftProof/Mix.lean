import LiftProof.Major
/-! An elementary version of the Schur-Horn inequality. -/
noncomputable section
namespace Lift96
open Finset
variable {n : ℕ}

def Stoch (P : Mat n) : Prop := (∀ i j,0 ≤ P i j) ∧
  (∀ i, ∑ j, P i j = 1) ∧ (∀ j, ∑ i, P i j = 1)

theorem diag_mix (P : Mat n) (h : Stoch P) (x : Vec n) (hx : Antitone x) :
    Dominated (fun i => ∑ j, P i j * x j) x := by
  constructor
  · rw [sum_comm]
    exact sum_congr rfl fun j _ => by rw [← sum_mul,h.2.2 j,one_mul]
  intro t
  let a := fun j => ∑ i, if i.val < t then P i j else 0
  have a0 (j : Fin n) : 0 ≤ a j := by
    refine sum_nonneg ?_
    intro i _
    split
    · exact h.1 i j
    · exact le_rfl
  have a1 (j : Fin n) : a j ≤ 1 := by
    rw [← h.2.2 j]
    refine sum_le_sum ?_
    intro i _
    split
    · exact le_rfl
    · exact h.1 i j
  have ae : ∑ j, a j = ∑ i : Fin n, if i.val < t then (1:ℝ) else 0 := by
    unfold a
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    by_cases ht : i.val < t
    · simp [ht,h.2.1]
    · simp [ht]
  have eq : initial (fun i => ∑ j, P i j * x j) t = ∑ j, a j * x j := by
    unfold initial a
    simp only [sum_mul]
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun j (i : Fin n) =>
      (if i.val < t then P i j else 0) * x j)]
    refine sum_congr rfl ?_
    intro i _
    by_cases ht : i.val < t <;> simp [ht]
  rw [eq]
  exact cap_aux x a hx a0 a1 t ae

theorem perm_maj (x : Vec n) (hx : Antitone x) (p : Equiv.Perm (Fin n)) :
    Dominated (x ∘ p) x := by
  let P : Mat n := Matrix.of fun i j => if p i = j then 1 else 0
  have g : Stoch P := by
    refine ⟨?_,?_,?_⟩
    · intro i j
      simp [P]
      split <;> norm_num
    · intro i
      simp [P]
    · intro j
      simp [P,← Equiv.eq_symm_apply]
  simpa [P,Function.comp_def] using diag_mix P g x hx

end Lift96
