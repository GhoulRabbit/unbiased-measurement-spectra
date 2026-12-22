import LiftProof.Faces
import LiftProof.ExtremePoints
/-! Dimension statements for arbitrary faces and both endpoint bodies. -/
noncomputable section
namespace Lift96
open Module
variable {n k : ℕ}

def dimA (A : Set (Vec k)) := finrank ℝ (vectorSpan ℝ A)

theorem dimA_pos (A : Set (Vec k)) : 0 < dimA A ↔ A.Nontrivial := by
  rw [dimA,Nat.pos_iff_ne_zero,Ne,Submodule.finrank_eq_zero]
  constructor
  · intro h
    by_contra ha
    apply h
    rcases A.eq_empty_or_nonempty with he | ⟨x,hx⟩
    · rw [he,vectorSpan_empty]
    · have hs : A ⊆ {x} := by
        intro y hy
        exact Set.mem_singleton_iff.mpr (Classical.byContradiction fun e => ha ⟨y,hy,x,hx,e⟩)
      exact bot_unique ((vectorSpan_mono ℝ hs).trans_eq (vectorSpan_singleton ℝ _))
  · rintro ⟨x,hx,y,hy,hne⟩ he
    have h : x-y ∈ vectorSpan ℝ A := vsub_mem_vectorSpan ℝ hx hy
    rw [he,Submodule.mem_bot,sub_eq_zero] at h
    exact hne h

theorem positive_faces (hn : 2 ≤ n) (A : Set (Vec k)) :
    (Convex ℝ A ∧ IsExtreme ℝ (K n k) A ∧ 0 < dimA A ∧ A ≠ K n k) ↔
    ∃ J : Finset (Fin k), 1 ≤ J.card ∧ J.card ≤ min (n-2) (k-1) ∧ 0 < k ∧
      A = sectionSet n J ∧ IsExposed ℝ (K n k) A ∧ dimA A = k-J.card := by
  haveI : NeZero n := ⟨by omega⟩
  rw [dimA_pos,face_classification hn]
  constructor
  · rintro ⟨J,hj,h1,h2,rfl⟩
    exact ⟨J,Finset.card_pos.mpr hj,by omega,by omega,rfl,section_exposed _ _,section_dimension h1⟩
  · rintro ⟨J,hj,h1,h2,h3,_⟩
    exact ⟨J,Finset.card_pos.mp hj,by omega,by omega,h3⟩

theorem extreme_geometry (hn : 2 ≤ n) (hk : 0 < k) {u : Vec k}
    (hu : u ∈ (K n k).extremePoints ℝ) :
    u ∉ (K n k).exposedPoints ℝ ↔
      (zeros u).Nonempty ∧ 0 < dimA (sectionSet n (zeros u)) := by
  rw [dimA_pos,nonexposed_iff hn hk hu]

theorem K_one (k : ℕ) : K 1 k = {fun _ => 1} := by
  ext v
  exact (body_one v).trans (funext_iff.symm)

theorem K_empty_index (n : ℕ) [NeZero n] : K n 0 = {0} := by
  have he : center n 0 = 0 := funext fun i => Fin.elim0 i
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨?_,fun _ _ => funext fun i => Fin.elim0 i⟩
  rw [← he]
  exact body_center _ _

end Lift96
