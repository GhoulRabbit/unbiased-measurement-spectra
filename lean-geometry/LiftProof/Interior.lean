import LiftProof.Maxima
import LiftProof.Dimension
/-! Chords between two different points with a positive midpoint pass through the interior. -/
noncomputable section
namespace Lift96
open Filter Finset
open scoped Topology
variable {n k : ℕ} {x y u : Vec k}

theorem extend_through {S : Set (Vec k)} (hu : u ∈ interior S) (x : Vec k) :
    ∃ y ∈ S, u ∈ openSegment ℝ x y := by
  let g : ℝ → Vec k := fun t => u + t • (u - x)
  have hg : Continuous g := by unfold g; fun_prop
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, g t ∈ S :=
    (tendsto_nhdsWithin_of_tendsto_nhds (s:=Set.Ioi (0:ℝ)) (hg.tendsto 0))
      (by simpa [g] using mem_interior_iff_mem_nhds.mp hu)
  obtain ⟨t,ht,hy⟩ := (pos_eventually.and he).exists
  refine ⟨g t,hy,t/(1+t),1/(1+t),by positivity,by positivity,?_,?_⟩
  · field_simp
    ring
  · funext i
    simp only [g,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    field_simp
    ring

def mix (x y : Vec k) : Vec k := (1/2:ℝ) • x + (1/2:ℝ) • y

theorem mix_open (x y : Vec k) : mix x y ∈ openSegment ℝ x y :=
  ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩

theorem mix_in {S : Set (Vec k)} (hc : Convex ℝ S) (hx : x ∈ S) (hy : y ∈ S) :
    mix x y ∈ S := hc hx hy (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)

theorem mix_pos [NeZero n] (hp : ∀ i, 0 < x i) (hy : Body n y) :
    ∀ i, 0 < mix x y i := by
  intro i
  simp only [mix,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linarith [hp i,body_nonneg hy i]

theorem mix_interior (hn : 2 ≤ n) (hx : x ∈ K n k) (hy : y ∈ K n k)
    (hne : x ≠ y) (hp : ∀ i, 0 < mix x y i) : mix x y ∈ interior (K n k) := by
  haveI : NeZero n := ⟨by omega⟩
  by_contra h
  have hc : Convex ℝ (K n k) := body_convex n k
  obtain ⟨w,hw,hm⟩ := supporting hn (mix_in hc hx hy) h
  have ex := Winners.bound hm hx
  have ey := Winners.bound hm hy
  have e : score w (mix x y) = (1/2) * score w x + (1/2) * score w y := by
    rw [mix,score_add,score_smul,score_smul]
  have aux (v : Vec k) (hv : v ∈ K n k) (he : score w (mix x y) = score w v) :
      v = mix x y := by
    exact positive_winner_unique hn hw hm hp ⟨hv,he ▸ hm.2⟩
  exact hne ((aux x hx (by linarith)).trans (aux y hy (by linarith)).symm)

end Lift96
