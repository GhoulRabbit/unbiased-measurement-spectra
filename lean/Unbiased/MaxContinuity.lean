import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Compactness.Compact

open Filter Topology
namespace Unbiased
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

theorem max_continuity {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (x : ℝ → X) (best : ∀ t y, f y + t * g y ≤ f (x t) + t * g (x t))
    (uniq : ∀ y, f (x 0) ≤ f y → y = x 0) : ContinuousAt x 0 := by
  rw [continuousAt_def]
  intro A hA
  obtain ⟨B,hB,op,mem⟩ := mem_nhds_iff.mp hA
  let S : Set (ℝ × X) := {p | f (x 0) + p.1 * g (x 0) ≤ f p.2 + p.1 * g p.2} ∩
    Prod.snd ⁻¹' Bᶜ
  have cl : IsClosed S := (isClosed_le
    (continuous_const.add (continuous_fst.mul continuous_const))
    ((hf.comp continuous_snd).add (continuous_fst.mul (hg.comp continuous_snd)))).inter
      (op.isClosed_compl.preimage continuous_snd)
  have out : (0:ℝ) ∉ Prod.fst '' S := by
    rintro ⟨⟨t,y⟩,⟨hy,hnot⟩,ht⟩
    change t = 0 at ht
    subst t
    have eq := uniq y (by simpa using hy)
    exact hnot (show y ∈ B from eq.symm ▸ mem)
  apply Filter.mem_of_superset ((isClosedMap_fst_of_compactSpace S cl).isOpen_compl.mem_nhds out)
  intro t ht
  apply hB
  by_contra hn
  exact ht ⟨(t,x t),⟨best t (x 0),hn⟩,rfl⟩

theorem max_deriv {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (x : ℝ → X) (best : ∀ t y, f y + t * g y ≤ f (x t) + t * g (x t))
    (uniq : ∀ y, f (x 0) ≤ f y → y = x 0) :
    HasDerivAt (fun t => f (x t) + t * g (x t)) (g (x 0)) 0 := by
  have hc := max_continuity hf hg x best uniq
  have lim : Tendsto (fun t => g (x t)) (𝓝[≠] (0:ℝ)) (𝓝 (g (x 0))) :=
    (hg.continuousAt.tendsto.comp hc.tendsto).mono_left nhdsWithin_le_nhds
  rw [hasDerivAt_iff_tendsto_slope]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun t => min (g (x 0)) (g (x t))) _ (𝓝 (g (x 0))) from
      by simpa using (tendsto_const_nhds (x := g (x 0))).min lim)
    (show Tendsto (fun t => max (g (x 0)) (g (x t))) _ (𝓝 (g (x 0))) from
      by simpa using (tendsto_const_nhds (x := g (x 0))).max lim) ?_ ?_
  all_goals
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ne : t ≠ 0 := ht
    have a := best t (x 0)
    have b := best 0 (x t)
    simp only [slope_def_field,sub_zero,zero_mul,add_zero]
  · rcases lt_or_gt_of_ne ne with hn|hp
    · exact (min_le_right _ _).trans ((le_div_iff_of_neg hn).mpr (by linarith))
    · exact (min_le_left _ _).trans ((le_div_iff₀ hp).mpr (by linarith))
  · rcases lt_or_gt_of_ne ne with hn|hp
    · exact ((div_le_iff_of_neg hn).mpr (by linarith) : _ ≤ g (x 0)).trans (le_max_left _ _)
    · exact ((div_le_iff₀ hp).mpr (by linarith) : _ ≤ g (x t)).trans (le_max_right _ _)
end Unbiased
