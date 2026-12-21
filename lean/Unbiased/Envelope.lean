import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Topology.Compactness.Compact
open Filter Topology
namespace Unbiased

variable {X E : Type*} [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem envelope {g : X → E →L[ℝ] ℝ} (hg : Continuous g) (s : E → X)
    (best : ∀ z y, g y z ≤ g (s z) z) (w : E)
    (uniq : ∀ y, g (s w) w ≤ g y w → y = s w) :
    HasFDerivAt (fun z => g (s z) z) (g (s w)) w := by
  have ct : ContinuousAt s w := by
    rw [continuousAt_def]
    intro A hA
    obtain ⟨B,hB,op,mem⟩ := mem_nhds_iff.mp hA
    let S : Set (E × X) := {p | g (s w) p.1 ≤ g p.2 p.1} ∩ Prod.snd ⁻¹' Bᶜ
    have cl : IsClosed S := (isClosed_le
      ((g (s w)).continuous.comp continuous_fst)
      ((hg.comp continuous_snd).clm_apply continuous_fst)).inter
        (op.isClosed_compl.preimage continuous_snd)
    have out : w ∉ Prod.fst '' S := by
      rintro ⟨⟨t,y⟩,⟨hy,hnot⟩,ht⟩
      change t = w at ht
      subst t
      exact hnot (show y ∈ B from (uniq y hy).symm ▸ mem)
    apply Filter.mem_of_superset ((isClosedMap_fst_of_compactSpace S cl).isOpen_compl.mem_nhds out)
    intro t ht
    apply hB
    refine Classical.byContradiction fun hn => ?_
    exact ht ⟨(t,s t),⟨best t (s w),hn⟩,rfl⟩
  rw [hasFDerivAt_iff_tendsto]
  have lim : Tendsto (fun z => ‖g (s z) - g (s w)‖) (𝓝 w) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (hg.continuousAt.tendsto.comp ct.tendsto)
  refine squeeze_zero (fun _ => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) ?_ lim
  intro z
  by_cases e : z = w
  · simp [e]
  rw [inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr e))]
  rw [Real.norm_eq_abs, map_sub, abs_of_nonneg (by linarith [best z (s w)])]
  have bound := (g (s z) - g (s w)).le_opNorm (z-w)
  rw [ContinuousLinearMap.sub_apply,map_sub,map_sub,Real.norm_eq_abs,mul_comm] at bound
  linarith [le_abs_self (g (s z) z - g (s z) w - (g (s w) z - g (s w) w)),best w (s z)]

end Unbiased
