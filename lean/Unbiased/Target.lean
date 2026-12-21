import Unbiased.Flat

/-! A concrete scalar comparison at every step. The reference polynomial
is the repeated differential operator applied to X^n. -/
noncomputable section
open Matrix Polynomial Finset
namespace Unbiased

def target (n : ℕ) : ℕ → ℂ[X]
  | 0 => X^n
  | j+1 => target n j - C ((n:ℂ)⁻¹) * derivative (target n j)

variable (D : Type*) [Fintype D] [DecidableEq D]

def updateSpec (v : D → ℝ) := ((diag_star v).add (flat_star (D := D))).eigenvalues

def eigenList : ℕ → D → ℝ
  | 0 => fun _ => 0
  | j+1 => updateSpec D (eigenList j)

theorem updated (j : ℕ) :
    (asDiag (eigenList D (j+1))).charpoly =
      (asDiag (eigenList D j) + flat D).charpoly ∧
    ∀ k : ℕ, trace (asDiag (eigenList D (j+1)) ^ k) =
      trace ((asDiag (eigenList D j) + flat D) ^ k) := by
  have h := same_spectrum ((diag_star (eigenList D j)).add (flat_star (D := D)))
  exact ⟨h.1.symm, fun k => (h.2 k).symm⟩

theorem eigenList_charpoly (j : ℕ) :
    (asDiag (eigenList D j)).charpoly = target (Fintype.card D) j := by
  induction j with
  | zero =>
    rw [asDiag,diag_polynomial]
    simp [target,eigenList]
  | succ j ih =>
    unfold asDiag at ih
    rw [(updated D j).1,asDiag,flat,rank_one_step,target,ih, freq]
    simp

variable [Nonempty D]
def standardModel : Model (Mat D) where
  atStep j := reference (eigenList D j)
  scalar j := reference_scalar _
  start := by
    intro k
    change (normalized D).tr (asDiag (eigenList D 0)^k) = _
    have hz : asDiag (eigenList D 0) = 0 := by
      apply Matrix.ext
      intro i j
      simp [asDiag,eigenList,diagonal_apply]
    rw [hz]
    split
    · rename_i h
      rw [h,pow_zero,(normalized D).normalized]
    · rename_i h
      rw [zero_pow h,map_zero]
  transfer := by
    intro j k
    change (normalized D).tr (asDiag (eigenList D (j+1)) ^ k) =
      (normalized D).tr ((asDiag (eigenList D j) + flat D) ^ k)
    rw [normalized_apply,normalized_apply,(updated D j).2 k]

theorem model_m (j k : ℕ) : ((standardModel D).atStep j).m k =
    freq D * (powerSum (target (Fintype.card D) j) k).re := by
  change (normalized D).tr (asDiag (eigenList D j)^k) = _
  rw [normalized_apply,← eigenList_charpoly D j, powerSum_trace (diag_star _)]

theorem model_weight (j : ℕ) : ((standardModel D).atStep j).w = freq D :=
  flat_mass

end Unbiased
