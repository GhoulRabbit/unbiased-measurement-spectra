import LiftProof.Chain
import Mathlib.Algebra.Polynomial.Roots
/-! The recurrence computes a complete real root list. -/
noncomputable section
open Matrix Finset Polynomial Unbiased
namespace Lift96
variable {n k : ℕ} {A U : Mat n} {x : Vec n}

theorem resolution.char (h : resolution A x U) :
    charpoly A = charpoly (diagonal x) := by
  let E : Mat n →+* Matrix (Fin n) (Fin n) ℝ[X] := (C : ℝ →+* ℝ[X]).mapMatrix
  have hu : E Uᵀ * E U = 1 := by rw [← map_mul,h.2.1.1,map_one]
  have e : A * U = U * diagonal x := by
    rw [h.2.2, Matrix.mul_assoc, h.2.1.1, mul_one]
  have hh : charmatrix A * E U = E U * charmatrix (diagonal x) := by
    change (Matrix.scalar (Fin n) X - E A) * E U =
      E U * (Matrix.scalar (Fin n) X - E (diagonal x))
    rw [sub_mul,mul_sub,← map_mul, ← map_mul,e]
    have comm : Commute (Matrix.scalar (Fin n) X) (E U) :=
      Matrix.scalar_commute _ (fun _ => Commute.all _ _) _
    rw [comm.eq]
  have z : charmatrix (diagonal x) = E Uᵀ * (charmatrix A * E U) := by
    rw [hh,← Matrix.mul_assoc,hu,one_mul]
  rw [charpoly, charpoly,z,det_mul,det_mul,mul_left_comm,← det_mul,hu,det_one,mul_one]

def rootPoly (n : ℕ) : {k : ℕ} → Vec k → ℝ[X]
  | 0, _ => X ^ n
  | k+1, w => rootPoly n (drop w) -
      C (w (Fin.last k) / n) * derivative (rootPoly n (drop w))

theorem Rec.char_eq {w : Vec k} (r : Rec 0 w x) :
    rootPoly n w = charpoly (diagonal x) := by
  induction k generalizing x with
  | zero =>
    have h : x = 0 := r
    rw [rootPoly,h,diag_polynomial]
    simp
  | succ k ih =>
    obtain ⟨c,V,hc,hv⟩ := r
    rw [rootPoly, ih hc,← hv.char,Stage,rank_one_step]

theorem roots_by_index {w : Vec k} (r : Rec 0 w x) (t : ℝ) :
    (rootPoly n w).eval t = 0 ↔ ∃ i, t = x i := by
  rw [r.char_eq,diag_polynomial,Polynomial.eval_prod]
  simp [Finset.prod_eq_zero_iff, sub_eq_zero]

def RootSet (n : ℕ) (w : Vec k) := {t : ℝ | (rootPoly n w).eval t = 0}

theorem greatest_root [NeZero n] {w : Vec k} (r : Rec 0 w x) :
    IsGreatest (RootSet n w) (x 0) := by
  refine ⟨(roots_by_index r _).mpr ⟨0,rfl⟩,?_⟩
  intro t ht
  obtain ⟨i,rfl⟩ := (roots_by_index r _).mp ht
  exact r.sorted (fun _ _ _ => le_rfl) (Fin.le_def.mpr (Nat.zero_le _))

def apex (n : ℕ) [NeZero n] : Vec n := fun i => if i = 0 then 1 else 0

theorem apex_prob (n : ℕ) [NeZero n] : Prob (apex n) := by
  refine ⟨?_,?_,by simp [apex]⟩
  · intro i j hij
    by_cases hj : j = 0
    · have hi : i = 0 := le_antisymm (hj ▸ hij) (Fin.le_def.mpr (Nat.zero_le _))
      simp [hi,hj]
    simp only [apex,ite_eq_right hj]
    split <;> norm_num
  · intro i
    unfold apex
    split <;> norm_num

theorem score_apex [NeZero n] (x : Vec n) : score x (apex n) = x 0 := by simp [score,apex]

theorem root_support [NeZero n] (w : Vec k) :
    ∃ u, Chain (apex n) u ∧ IsGreatest (RootSet n w) (score w u) ∧
      ∀ v, Chain (apex n) v → score w v ≤ score w u := by
  obtain ⟨a,hr⟩ := has_rec (0 : Vec n) w
  obtain ⟨u,hu,he⟩ := chain_attains hr (apex_prob n)
  refine ⟨u,hu,?_,?_⟩
  · rw [he,score_apex]
    exact greatest_root hr
  · rw [he]
    exact fun _ h => chain_bound hr h

end Lift96
