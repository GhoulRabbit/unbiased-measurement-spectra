import LiftProof.Exposure
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-! Independent variations of the coordinates and supporting functionals. -/
noncomputable section
namespace Lift96
open Finset
variable {n k : ℕ} {u : Vec k}

theorem center_pos (n k : ℕ) [NeZero n] (i : Fin k) : 0 < center n k i := by
  exact inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos _))

theorem center_zero_last (hn : 2 ≤ n) (k : ℕ) :
    Body n (extend (center n k) 0) := by
  cases n with
  | zero => omega
  | succ n =>
    haveI : NeZero n := ⟨by omega⟩
    have he : center (n+1) k = ratio n • center n k := by
      funext i
      simp only [center,Pi.smul_apply,smul_eq_mul,ratio,Nat.cast_succ]
      have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
      field_simp
    rw [he,suppression]
    exact body_center _ _

def cut (n : ℕ) (i : Fin k) : Vec k := fun j => if j=i then 0 else (n:ℝ)⁻¹

theorem body_cut (hn : 2 ≤ n) (i : Fin k) : Body n (cut n i) := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    let e := Equiv.swap (Fin.last k) i
    have h : cut n i ∘ e = extend (center n k) 0 := by
      funext j
      refine Fin.lastCases ?_ (fun b => ?_) j
      · simp [cut,e]
      · have he : e b.castSucc ≠ i := by
          rw [← show e (Fin.last k) = i by simp [e],Ne,Equiv.apply_eq_iff_eq]
          exact Fin.castSucc_ne_last _
        simp [cut,he,extend,center]
    rw [← body_reindex n _ e,h]
    exact center_zero_last hn _

theorem body_span (hn : 2 ≤ n) (k : ℕ) : vectorSpan ℝ (K n k) = ⊤ := by
  haveI : NeZero n := ⟨by omega⟩
  have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  apply top_unique
  intro u _
  let T := vectorSpan ℝ (K n k)
  have h (i : Fin k) : (Pi.single i (u i) : Vec k) ∈ T := by
    have hd : center n k - cut n i ∈ T :=
      vsub_mem_vectorSpan ℝ (show center n k ∈ K n k from body_center _ _)
        (show cut n i ∈ K n k from body_cut hn _)
    have he : Pi.single i (u i) = (u i * (n:ℝ)) • (center n k - cut n i) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [cut,center,mul_assoc,hn']
      · simp [Pi.single_apply,hj,cut,center]
    exact he.symm ▸ T.smul_mem _ hd
  have he : ∑ i, (Pi.single i (u i) : Vec k) = u := by
    funext i
    simp [sum_apply,sum_pi_single]
  exact he ▸ T.sum_mem (fun i _ => h i)

theorem interior_K (hn : 2 ≤ n) (k : ℕ) : (interior (K n k)).Nonempty := by
  haveI : NeZero n := ⟨by omega⟩
  have he : (K n k).Nonempty := ⟨center n k,body_center _ _⟩
  have hc : Convex ℝ (K n k) := body_convex n k
  rw [hc.interior_nonempty_iff_affineSpan_eq_top,
    ← AffineSubspace.direction_eq_top_iff_of_nonempty
     (he.mono (subset_affineSpan ℝ (K n k))),direction_affineSpan,body_span hn]

theorem supporting (hn : 2 ≤ n) (hu : u ∈ K n k) (h : u ∉ interior (K n k)) :
    ∃ w : Vec k, w ≠ 0 ∧ u ∈ Winners n w := by
  haveI : NeZero n := ⟨by omega⟩
  have hc : Convex ℝ (K n k) := body_convex n k
  have hint := interior_K hn k
  obtain ⟨f,hf⟩ := geometric_hahn_banach_open_point hc.interior isOpen_interior h
  obtain ⟨w,hw⟩ := as_score f
  refine ⟨w,?_,mem_winners.mpr ⟨hu,?_⟩⟩
  · obtain ⟨x,hx⟩ := hint
    have he := hf x hx
    rintro rfl
    simp [hw,score] at he
  · intro v hv
    have hs : interior (K n k) ⊆ {x | f x ≤ f u} := fun x hx => (hf x hx).le
    have hs' := closure_minimal hs (isClosed_le f.continuous continuous_const)
    rw [hc.closure_interior_eq_closure_of_nonempty_interior hint] at hs'
    rw [← hw,← hw]
    exact hs' (subset_closure hv)

end Lift96
