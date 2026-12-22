import LiftProof.WeightedRoot
import Mathlib.Analysis.Convex.Exposed
/-! Nonempty coordinate sections are exposed, and all linear objectives are scores. -/
noncomputable section
namespace Lift96
open Finset
variable {k n : ℕ} {u w : Vec k}

def K (n k : ℕ) : Set (Vec k) := {u | Body n u}

def score_map (w : Vec k) : Vec k →L[ℝ] ℝ where
  toFun := score w
  map_add' := score_add w
  map_smul' := fun c u => score_smul w u c
  cont := by unfold score; fun_prop

theorem as_score (f : Vec k →L[ℝ] ℝ) : ∃ w : Vec k, ∀ x, f x = score w x := by
  let basis (i : Fin k) : Vec k := fun j => if i=j then 1 else 0
  refine ⟨fun i => f (basis i),?_⟩
  intro x
  have e : (∑ i, x i • basis i) = x := by
    funext i
    simp [sum_apply,basis]
  calc
    _ = f (∑ i, x i • basis i) := by rw [e]
    _ = _ := by
      rw [map_sum,score]
      exact sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]

theorem mem_winners [NeZero n] :
    u ∈ Winners n w ↔ u ∈ K n k ∧ ∀ v ∈ K n k, score w v ≤ score w u := by
  refine ⟨fun h => ⟨h.1,fun _ hv => Winners.bound h hv⟩,?_⟩
  rintro ⟨h,hmax⟩
  obtain ⟨v,hv,hm,_⟩ := root_support (n:=n) w
  have he := le_antisymm (hmax v (rec_test hv)) ((show Body n u from h) w _ hm)
  exact ⟨h,he ▸ hm⟩

theorem winners_exposed [NeZero n] (w : Vec k) : IsExposed ℝ (K n k) (Winners n w) := by
  intro _
  exact ⟨score_map w,Set.ext fun _ => mem_winners⟩

theorem exposed_winners [NeZero n] {A : Set (Vec k)} (h : IsExposed ℝ (K n k) A)
    (ha : A.Nonempty) : ∃ w, A = Winners n w := by
  obtain ⟨f,hf⟩ := h ha
  obtain ⟨w,hw⟩ := as_score f
  refine ⟨w,?_⟩
  rw [hf]
  ext u
  simp only [Set.mem_setOf_eq,hw,mem_winners]

theorem section_exposed (n : ℕ) [NeZero n] (J : Finset (Fin k)) :
    IsExposed ℝ (K n k) (sectionSet n J) := by
  rintro ⟨z,hz,hzero⟩
  refine ⟨score_map (penalty J),?_⟩
  ext u
  change (Body n u ∧ ∀ i ∈ J, u i = 0) ↔
    Body n u ∧ ∀ v ∈ K n k, score (penalty J) v ≤ score (penalty J) u
  refine and_congr_right fun hu => ?_
  rw [← (penalty_max J hu).2]
  constructor
  · intro he v hv
    rw [he]
    exact (penalty_max J (show Body n v from hv)).1
  · intro hh
    exact le_antisymm (penalty_max J hu).1 (((penalty_max J hz).2.mpr hzero).symm.trans_le
      (hh z hz))

theorem section_convex (n : ℕ) [NeZero n] (J : Finset (Fin k)) :
    Convex ℝ (sectionSet n J) := (section_exposed n J).convex (body_convex n k)

theorem section_extreme (n : ℕ) [NeZero n] (J : Finset (Fin k)) :
    IsExtreme ℝ (K n k) (sectionSet n J) := (section_exposed n J).isExtreme

end Lift96
