import LiftProof.LiftMain
import LiftProof.FaceDimension
import LiftProof.Spectra
/-! Theorem 1.3. All coordinates, all real weights, no existence hypothesis on measurements. -/
noncomputable section
namespace Lift96
variable {n k : ℕ}

theorem geometry (hn : 2 ≤ n) (hk : 2 ≤ k) :
    (∀ w : Vec k, ∃ a : ℝ, IsGreatest (RootSet n w) a ∧ IsGreatest (score w '' K n k) a) ∧
    (∀ u : Vec k, u ∈ K n k ↔
      ∃ (M : Fin k → Mat n) (s : Edge k n → ℝ) (Z : Edge k n → Mat n), Feasible u M s Z) ∧
    Fintype.card (Block k n) = k + 2*(k-1)*(n-1) ∧
    (∀ J : Finset (Fin k), sectionSet n J = ∅ ↔ n ≤ J.card) ∧
    (∀ J : Finset (Fin k), J.card < n → remaining J '' sectionSet n J =
      (fun v : Vec (k-J.card) => ((↑(n-J.card) : ℝ) / n) • v) '' K (n-J.card) (k-J.card)) ∧
    (∀ l : ℕ, K 1 l = {fun _ => 1}) ∧ (∀ b : ℕ, 0 < b → K b 0 = {0}) ∧
    (∀ A : Set (Vec k),
      (Convex ℝ A ∧ IsExtreme ℝ (K n k) A ∧ 0 < dimA A ∧ A ≠ K n k) ↔
      ∃ J : Finset (Fin k), 1 ≤ J.card ∧ J.card ≤ min (n-2) (k-1) ∧
        A = sectionSet n J ∧ IsExposed ℝ (K n k) A ∧ dimA A = k-J.card) ∧
    (∀ u ∈ (K n k).extremePoints ℝ, u ∉ (K n k).exposedPoints ℝ ↔
      (zeros u).Nonempty ∧ 0 < dimA (sectionSet n (zeros u))) ∧
    (DirectSpectra (K n k) ↔ n = 2) := by
  haveI : NeZero n := ⟨by omega⟩
  refine ⟨exact_support,lift_iff,block_count _ _,?_,coordinate_section n,K_one,?_,?_,
    fun _ hu => extreme_geometry hn (by omega) hu,direct_iff_two hn hk⟩
  · intro J
    rw [← Set.not_nonempty_iff_eq_empty,section_nonempty,not_lt]
  · intro b hb
    haveI : NeZero b := ⟨by omega⟩
    exact K_empty_index b
  · intro A
    rw [positive_faces hn]
    simp only [show 0 < k by omega,true_and]

end Lift96
