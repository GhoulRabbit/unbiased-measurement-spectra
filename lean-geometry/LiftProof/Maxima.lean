import LiftProof.Exposure
import LiftProof.Singular
/-! A nontrivial supporting face is forced to be a coordinate section. -/
noncomputable section
namespace Lift96
open Polynomial Finset
variable {n k : ℕ} {u v w : Vec k}

def zeros (u : Vec k) := univ.filter (fun i => u i = 0)
def active (w : Vec k) := univ.filter (fun i => w i ≠ 0)

@[simp] theorem mem_zeros {i : Fin k} : i ∈ zeros u ↔ u i = 0 := by simp [zeros]
@[simp] theorem mem_active {i : Fin k} : i ∈ active w ↔ w i ≠ 0 := by simp [active]

theorem at_zeros (hu : Body n u) : u ∈ sectionSet n (zeros u) :=
  ⟨hu,fun _ hi => mem_zeros.mp hi⟩

theorem active_nonempty (hw : w ≠ 0) : (active w).Nonempty := by
  by_contra h
  apply hw
  funext i
  exact Classical.byContradiction fun hi => h ⟨i,mem_active.mpr hi⟩

theorem weighted_zero [NeZero n] (hu : Body n u) (hw : ∀ i, w i ≤ 0) :
    score w u = 0 ↔ ∀ i ∈ active w, u i = 0 := by
  rw [score,sum_eq_zero_iff_of_nonpos
    (fun i _ => mul_nonpos_of_nonpos_of_nonneg (hw i) (body_nonneg hu i))]
  constructor
  · intro h i hi
    exact (mul_eq_zero.mp (h i (mem_univ _))).resolve_left (mem_active.mp hi)
  · intro h i _
    by_cases hi : w i = 0
    · exact mul_eq_zero_of_left hi _
    · exact mul_eq_zero_of_right _ (h i (mem_active.mpr hi))

theorem winners_section [NeZero n] (hu : u ∈ Winners n w)
    (h : score w u = 0 ∧ ∀ i, w i ≤ 0) : Winners n w = sectionSet n (active w) := by
  ext v
  constructor
  · intro hv
    exact ⟨hv.1,(weighted_zero hv.1 h.2).mp ((hv.2.unique hu.2).trans h.1)⟩
  · rintro ⟨hv,hz⟩
    exact ⟨hv,((h.1.trans ((weighted_zero hv h.2).mpr hz).symm) ▸ hu.2)⟩

theorem joint_section (hn : 2 ≤ n) (hu : u ∈ Winners n w) (hv : v ∈ Winners n w)
    (hne : u ≠ v) : Winners n w = sectionSet n (active w) := by
  haveI : NeZero n := ⟨by omega⟩
  have h0 : (derivative (rootPoly n w)).eval (score w u) = 0 :=
    Classical.byContradiction fun h => hne (simple_single hu.2 h hu hv)
  exact winners_section hu (multiple_nonpos hn hu.2 h0)

theorem zero_section (hn : 2 ≤ n) (hu : u ∈ Winners n w) (hz : (zeros u).Nonempty) :
    sectionSet n (zeros u) ⊆ Winners n w := by
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨i,hi⟩ := hz
  have e := winners_section hu (touches_zero hn hu i (mem_zeros.mp hi))
  have hm := hu
  rw [e] at hm ⊢
  exact fun v hv => ⟨hv.1,fun j hj => hv.2 j (mem_zeros.mpr (hm.2 j hj))⟩

theorem exposed_multiple (hn : 2 ≤ n) {A : Set (Vec k)}
    (h : IsExposed ℝ (K n k) A) (hm : A.Nontrivial) (hp : A ≠ K n k) :
    ∃ J : Finset (Fin k), J.Nonempty ∧ A = sectionSet n J := by
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨w,rfl⟩ := exposed_winners h hm.nonempty
  obtain ⟨u,hu,v,hv,hne⟩ := hm
  have hz : w ≠ 0 := by
    rintro rfl
    apply hp
    ext x
    simp [mem_winners,score]
  exact ⟨active w,active_nonempty hz,joint_section hn hu hv hne⟩

theorem singleton_forced (hn : 2 ≤ n) (hu : u ∈ (K n k).exposedPoints ℝ)
    (hz : (zeros u).Nonempty) : (sectionSet n (zeros u)).Subsingleton := by
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨w,hw⟩ := exposed_winners (mem_exposedPoints_iff_exposed_singleton.mp hu)
    (Set.singleton_nonempty _)
  have hm : u ∈ Winners n w := hw ▸ Set.mem_singleton _
  have hs := zero_section hn hm hz
  rw [← hw] at hs
  exact fun _ hx _ hy => Set.subsingleton_singleton (hs hx) (hs hy)


theorem positive_winner_unique (hn : 2 ≤ n) (hw : w ≠ 0) (hu : u ∈ Winners n w)
    (hpos : ∀ i, 0 < u i) (hv : v ∈ Winners n w) : v = u := by
  by_contra h
  obtain ⟨i,hi⟩ := active_nonempty hw
  rw [joint_section hn hv hu h] at hu
  exact (hpos i).ne' (hu.2 i hi)

theorem positive_winner_exposed (hn : 2 ≤ n) (hw : w ≠ 0) (hu : u ∈ Winners n w)
    (hpos : ∀ i, 0 < u i) : u ∈ (K n k).exposedPoints ℝ := by
  haveI : NeZero n := ⟨by omega⟩
  have hs : Winners n w = {u} :=
    Set.eq_singleton_iff_unique_mem.mpr ⟨hu,fun _ h => positive_winner_unique hn hw hu hpos h⟩
  rw [mem_exposedPoints_iff_exposed_singleton,← hs]
  exact winners_exposed w

end Lift96
