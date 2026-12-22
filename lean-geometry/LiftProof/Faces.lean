import LiftProof.Interior
/-! A face with two distinct points fills the section determined by its common zeros. -/
noncomputable section
namespace Lift96
open Finset
variable {n k : ℕ} {A : Set (Vec k)} {x y : Vec k} {J : Finset (Fin k)}

theorem mix_zeros [NeZero n] (hx : Body n x) (hy : Body n y) :
    zeros (mix x y) ⊆ zeros x ∧ zeros (mix x y) ⊆ zeros y := by
  have e (i : Fin k) (hi : i ∈ zeros (mix x y)) : x i = 0 ∧ y i = 0 := by
    have h := mem_zeros.mp hi
    simp only [mix,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h
    constructor <;> linarith [body_nonneg hx i,body_nonneg hy i]
  exact ⟨fun i hi => mem_zeros.mpr (e i hi).1,fun i hi => mem_zeros.mpr (e i hi).2⟩

theorem common_zeros [NeZero n] (ha : A ⊆ K n k) (hc : Convex ℝ A) (ht : A.Nonempty) :
    ∃ u ∈ A, A ⊆ sectionSet n (zeros u) := by
  classical
  obtain ⟨p,hp⟩ := ht
  have h : ∃ d : ℕ, ∃ u ∈ A, (zeros u).card = d := ⟨_,p,hp,rfl⟩
  obtain ⟨u,hu,he⟩ := Nat.find_spec h
  refine ⟨u,hu,?_⟩
  intro v hv
  have hm := mix_in hc hu hv
  obtain ⟨h1,h2⟩ := mix_zeros (n:=n) (ha hu) (ha hv)
  have hle : (zeros u).card ≤ (zeros (mix u v)).card :=
    he.trans_le (Nat.find_min' h ⟨_,hm,rfl⟩)
  have eq := eq_of_subset_of_card_le h1 hle
  rw [eq] at h2
  exact ⟨ha hv,fun _ hj => mem_zeros.mp (h2 hj)⟩

theorem pull_positive (hn : J.card < n) {a : Vec (k-J.card)} (ha : Body (n-J.card) a)
    (hz : J = zeros (put n J a)) : ∀ i, 0 < a i := by
  haveI : NeZero (n-J.card) := ⟨by omega⟩
  intro i
  apply (body_nonneg ha i).lt_of_ne
  intro h
  have hh : (retained J i).val ∈ zeros (put n J a) := by
    rw [mem_zeros,put_keep,← h,mul_zero]
  exact (retained J i).property ((congrArg (fun S : Finset (Fin k) => (retained J i).val ∈ S) hz).mpr hh)

theorem fills_section [NeZero n] (hf : IsExtreme ℝ (K n k) A) (hc : Convex ℝ A)
    (ht : A.Nontrivial) (hx : x ∈ A) (hz : J = zeros x) (ha : A ⊆ sectionSet n J) :
    A = sectionSet n J := by
  have hm := ht.mono ha
  obtain ⟨hn,_⟩ := (section_nontrivial n J).mp hm
  have h : J.card < n := by omega
  haveI : NeZero (n-J.card) := ⟨by omega⟩
  have hy' : ∃ y ∈ A, x ≠ y := by
    obtain ⟨a,ha',b,hb,hne⟩ := ht
    by_cases he : x = a
    · exact ⟨b,hb,he.symm ▸ hne⟩
    · exact ⟨a,ha',he⟩
  obtain ⟨y,hy,hne⟩ := hy'
  refine Set.Subset.antisymm ha ?_
  rw [section_image n J h] at ha ⊢
  obtain ⟨a,hA,rfl⟩ := ha hx
  obtain ⟨b,hB,rfl⟩ := ha hy
  have hab : a ≠ b := fun e => hne (congrArg (put n J) e)
  have hp := pull_positive h hA hz
  have hi := mix_interior (by omega : 2 ≤ n-J.card) hA hB hab (mix_pos hp hB)
  have hz' : put n J (mix a b) ∈ A := by
    rw [mix,map_add,map_smul,map_smul]
    exact mix_in hc hx hy
  rintro _ ⟨c,hc',rfl⟩
  obtain ⟨d,hd,s,t,hs,ht',he,hst⟩ := extend_through hi c
  have mem (v : Vec (k-J.card)) (hv : v ∈ K (n-J.card) (k-J.card)) : put n J v ∈ K n k := by
    have hv' : put n J v ∈ sectionSet n J := by
      rw [section_image n J h]
      exact ⟨v,hv,rfl⟩
    exact hv'.1
  refine (hf.2 (mem c hc') (mem d hd) hz' ⟨s,t,hs,ht',he,?_⟩).1
  rw [← hst,map_add,map_smul,map_smul]

theorem proper_section [NeZero n] (hj : J.Nonempty) : sectionSet n J ≠ K n k := by
  intro h
  obtain ⟨i,hi⟩ := hj
  have hc : center n k ∈ sectionSet n J := h.symm ▸ (show center n k ∈ K n k from body_center _ _)
  exact (center_pos n k i).ne' (hc.2 i hi)

theorem face_classification (hn : 2 ≤ n) (A : Set (Vec k)) :
    (Convex ℝ A ∧ IsExtreme ℝ (K n k) A ∧ A.Nontrivial ∧ A ≠ K n k) ↔
    ∃ J : Finset (Fin k), J.Nonempty ∧ J.card + 2 ≤ n ∧ J.card < k ∧ A = sectionSet n J := by
  haveI : NeZero n := ⟨by omega⟩
  constructor
  · rintro ⟨hc,hf,ht,hp⟩
    obtain ⟨x,hx,ha⟩ := common_zeros hf.1 hc ht.nonempty
    obtain ⟨h1,h2⟩ := (section_nontrivial n (zeros x)).mp (ht.mono ha)
    have he := fills_section hf hc ht hx rfl ha
    refine ⟨zeros x,?_,h1,h2,he⟩
    by_contra hj
    rw [not_nonempty_iff_eq_empty.mp hj] at he
    apply hp
    rw [he]
    ext u
    simp [sectionSet,K]
  · rintro ⟨J,hj,h1,h2,rfl⟩
    exact ⟨section_convex _ _,section_extreme _ _,(section_nontrivial n J).mpr ⟨h1,h2⟩,
      proper_section hj⟩

end Lift96
