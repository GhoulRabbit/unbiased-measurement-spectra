import LiftProof.Interior
/-! Classification of extreme points, including nonexposed extreme points. -/
noncomputable section
namespace Lift96
open Finset
variable {n k : ℕ} {u : Vec k}

theorem extreme_boundary {S : Set (Vec k)} (ht : S.Nontrivial)
    (hu : u ∈ S.extremePoints ℝ) : u ∉ interior S := by
  intro hi
  obtain ⟨x,hx,y,hy,hne⟩ := ht
  obtain ⟨a,ha,ha'⟩ := extend_through hi x
  obtain ⟨b,hb,hb'⟩ := extend_through hi y
  exact hne ((hu.2 hx ha ha').1.trans (hu.2 hy hb hb').1.symm)

theorem nonexposed_iff (hn : 2 ≤ n) (hk : 0 < k) (hu : u ∈ (K n k).extremePoints ℝ) :
    u ∉ (K n k).exposedPoints ℝ ↔
    (zeros u).Nonempty ∧ (sectionSet n (zeros u)).Nontrivial := by
  haveI : NeZero n := ⟨by omega⟩
  have hb : Body n u := hu.1
  constructor
  · intro h
    constructor
    · by_contra hz
      have hi := extreme_boundary ((K_nontrivial n k).mpr ⟨hn,hk⟩) hu
      obtain ⟨w,hw,hm⟩ := supporting hn hu.1 hi
      exact h (positive_winner_exposed hn hw hm fun i =>
        (body_nonneg hb i).lt_of_ne fun e => hz ⟨i,mem_zeros.mpr e.symm⟩)
    · by_contra hs
      have he : sectionSet n (zeros u) = {u} := by
        refine Set.eq_singleton_iff_unique_mem.mpr ⟨at_zeros hb,fun v hv => ?_⟩
        exact Classical.byContradiction fun hv' => hs ⟨v,hv,u,at_zeros hb,hv'⟩
      apply h
      rw [mem_exposedPoints_iff_exposed_singleton,← he]
      exact section_exposed _ _
  · rintro ⟨hz,x,hx,y,hy,hne⟩ he
    exact hne (singleton_forced hn he hz hx hy)

theorem nonexposed_card (hn : 2 ≤ n) (hk : 0 < k) (hu : u ∈ (K n k).extremePoints ℝ) :
    u ∉ (K n k).exposedPoints ℝ ↔
    (zeros u).Nonempty ∧ (zeros u).card + 2 ≤ n ∧ (zeros u).card < k := by
  haveI : NeZero n := ⟨by omega⟩
  rw [nonexposed_iff hn hk hu,section_nontrivial]

theorem positive_extreme (hn : 2 ≤ n) (hk : 0 < k) :
    ∃ u ∈ (K n k).extremePoints ℝ, ∀ i, 0 < u i := by
  haveI : NeZero n := ⟨by omega⟩
  let i : Fin k := ⟨0,hk⟩
  let w : Vec k := fun _ => 1
  obtain ⟨v,hv,hg,_⟩ := root_support (n:=n) w
  have hw : w ≠ 0 := by intro e; exact one_ne_zero (congrFun e i : (1:ℝ) = 0)
  have hm : v ∈ Winners n w := ⟨rec_test hv,hg⟩
  have hp (j : Fin k) : 0 < v j := by
    apply (body_nonneg hm.1 j).lt_of_ne
    intro e
    exact (not_le_of_gt (one_pos : (0:ℝ) < 1)) ((touches_zero hn hm j e.symm).2 i)
  exact ⟨v,exposedPoints_subset_extremePoints (positive_winner_exposed hn hw hm hp),hp⟩

theorem put_extreme {J : Finset (Fin k)} (h : J.card < n)
    {x : Vec (k-J.card)} (hx : x ∈ (K (n-J.card) (k-J.card)).extremePoints ℝ) :
    put n J x ∈ (K n k).extremePoints ℝ := by
  haveI : NeZero n := ⟨by omega⟩
  apply (section_extreme n J).extremePoints_subset_extremePoints
  rw [section_image n J h]
  refine ⟨⟨x,hx.1,rfl⟩,?_⟩
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ ⟨s,t,hs,ht,he,hst⟩
  have hs' : x ∈ openSegment ℝ a b := by
    refine ⟨s,t,hs,ht,he,put_inj h ?_⟩
    rw [map_add,map_smul,map_smul]
    exact hst
  obtain ⟨rfl,rfl⟩ := hx.2 ha hb hs'
  exact ⟨rfl,rfl⟩

theorem put_support {J : Finset (Fin k)} (h : J.card < n)
    {x : Vec (k-J.card)} (hp : ∀ i, 0 < x i) : zeros (put n J x) = J := by
  ext i
  rw [mem_zeros]
  by_cases hi : i ∈ J
  · exact iff_of_true (put_zeros _ _ _ i hi) hi
  · have he : 0 < put n J x i := by
      have e := put_keep n J x ((retained J).symm ⟨i,hi⟩)
      simp only [Equiv.apply_symm_apply] at e
      rw [e]
      exact mul_pos (ratioJ_pos h) (hp _)
    exact iff_of_false he.ne' hi

theorem exists_nonexposed (hn : 3 ≤ n) (hk : 2 ≤ k) :
    ∃ u ∈ (K n k).extremePoints ℝ, u ∉ (K n k).exposedPoints ℝ := by
  let J : Finset (Fin k) := {⟨0,by omega⟩}
  have hj : J.card = 1 := card_singleton _
  have h : J.card < n := by omega
  obtain ⟨x,hx,hp⟩ := positive_extreme (n:=n-J.card) (k:=k-J.card) (by omega) (by omega)
  have hu := put_extreme h hx
  refine ⟨_,hu,(nonexposed_card (by omega) (by omega) hu).mpr ?_⟩
  rw [put_support h hp]
  exact ⟨card_pos.mp (by omega),by omega,by omega⟩

end Lift96
