import LiftProof.Breadth
/-! Linear parametrization and affine dimension of coordinate sections. -/
noncomputable section
namespace Lift96
open Finset Module
variable {n k : ℕ}

def ratioJ (n : ℕ) (J : Finset (Fin k)) : ℝ := ((n-J.card : ℕ) : ℝ) / n

theorem ratioJ_pos {J : Finset (Fin k)} (h : J.card < n) : 0 < ratioJ n J :=
  div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))

def put (n : ℕ) (J : Finset (Fin k)) : Vec (k-J.card) →ₗ[ℝ] Vec k where
  toFun x i := if hi : i ∈ J then 0 else ratioJ n J * x ((retained J).symm ⟨i,hi⟩)
  map_add' x y := by
    funext i
    by_cases h : i ∈ J <;> simp [h,mul_add]
  map_smul' c x := by
    funext i
    by_cases h : i ∈ J <;> simp [h,mul_left_comm]

theorem put_zeros (n : ℕ) (J : Finset (Fin k)) (u : Vec (k-J.card)) :
    ∀ i ∈ J, put n J u i = 0 := by
  intro i hi
  simp [put,hi]

theorem put_keep (n : ℕ) (J : Finset (Fin k)) (x : Vec (k-J.card)) (i : Fin (k-J.card)) :
    put n J x (retained J i).val = ratioJ n J * x i := by
  simp [put,(retained J i).property]

theorem remaining_put (n : ℕ) (J : Finset (Fin k)) (u : Vec (k-J.card)) :
    remaining J (put n J u) = ratioJ n J • u := funext (put_keep _ _ _)

theorem put_inj {J : Finset (Fin k)} (h : J.card < n) : Function.Injective (put n J) := by
  intro v u e
  funext i
  have he := congrFun e (retained J i).val
  rw [put_keep,put_keep] at he
  exact mul_left_cancel₀ (ratioJ_pos h).ne' he

theorem remaining_inj (J : Finset (Fin k)) {u v : Vec k}
    (hu : ∀ i ∈ J, u i = 0) (hv : ∀ i ∈ J, v i = 0) (e : remaining J u = remaining J v) :
    u = v := by
  funext i
  by_cases h : i ∈ J
  · exact (hu i h).trans (hv i h).symm
  · simpa [remaining] using congrFun e ((retained J).symm ⟨i,h⟩)

theorem section_image (n : ℕ) (J : Finset (Fin k)) (h : J.card < n) :
    sectionSet n J = put n J '' K (n-J.card) (k-J.card) := by
  ext u
  constructor
  · intro hu
    have he := Set.mem_image_of_mem (remaining J) hu
    rw [coordinate_section n J h] at he
    obtain ⟨v,hv,heq⟩ := he
    refine ⟨v,hv,remaining_inj J (put_zeros _ _ _) hu.2 ?_⟩
    rw [remaining_put]
    exact heq
  · rintro ⟨v,hv,rfl⟩
    have he : remaining J (put n J v) ∈ remaining J '' sectionSet n J := by
      rw [coordinate_section n J h,remaining_put]
      exact ⟨v,hv,rfl⟩
    obtain ⟨x,hx,hx'⟩ := he
    exact (remaining_inj J hx.2 (put_zeros _ _ _) hx') ▸ hx

theorem section_dimension {J : Finset (Fin k)} (hn : J.card+2 ≤ n) :
    finrank ℝ (vectorSpan ℝ (sectionSet n J)) = k-J.card := by
  have h : J.card < n := by omega
  rw [section_image n J h]
  have he : Submodule.map (put n J) (vectorSpan ℝ (K (n-J.card) (k-J.card))) =
      vectorSpan ℝ (put n J '' K (n-J.card) (k-J.card)) :=
    (put n J).toAffineMap.vectorSpan_image_eq_submodule_map
  rw [← he,body_span (by omega : 2 ≤ n-J.card),Submodule.map_top,
    LinearMap.finrank_range_of_inj (put_inj h)]
  exact finrank_fin_fun ℝ

theorem K_nontrivial (n k : ℕ) [NeZero n] :
    (K n k).Nontrivial ↔ 2 ≤ n ∧ 0 < k := by
  constructor
  · rintro ⟨x,hx,y,hy,hne⟩
    constructor
    · by_contra! h
      have en : n = 1 := by have := NeZero.pos n; omega
      subst n
      exact hne (funext fun i => ((body_one _).mp hx i).trans ((body_one _).mp hy i).symm)
    · by_contra! h
      exact hne (funext fun i => by have := i.isLt; omega)
  · rintro ⟨hn,hk⟩
    let i : Fin k := ⟨0,hk⟩
    refine ⟨center n k,body_center _ _,cut n i,body_cut hn i,?_⟩
    intro he
    have hi := congrFun he i
    rw [cut,if_pos rfl] at hi
    exact (center_pos n k i).ne' hi

theorem section_nontrivial (n : ℕ) [NeZero n] (J : Finset (Fin k)) :
    (sectionSet n J).Nontrivial ↔ J.card+2 ≤ n ∧ J.card < k := by
  by_cases h : J.card < n
  · haveI : NeZero (n-J.card) := ⟨by omega⟩
    rw [section_image n J h,Set.image_nontrivial (put_inj h),K_nontrivial]
    omega
  · refine ⟨fun ht => (h ((section_nonempty n J).mp ht.nonempty)).elim,?_⟩
    omega

end Lift96
