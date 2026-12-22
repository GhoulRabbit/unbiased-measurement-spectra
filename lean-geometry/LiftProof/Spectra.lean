import LiftProof.KernelTrace
import LiftProof.Arrow
import LiftProof.ExtremePoints
/-! The exposedness obstruction for a direct spectrahedral representation. -/
noncomputable section
namespace Lift96
open Matrix
variable {d k n : ℕ} {x y : Vec k} {A : Mat d} {L : Vec k →ₗ[ℝ] Mat d}

theorem backtrack {t : ℝ} (ht : 0 < t) (x y : Vec k) :
    x ∈ openSegment ℝ y (x + t • (x-y)) := by
  refine ⟨t/(1+t),1/(1+t),by positivity,by positivity,?_,?_⟩
  · field_simp
    ring
  · funext i
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    field_simp
    ring

theorem direct_chord (hx : (A + L x).PosSemidef)
    {r : ℝ} (hr : 0 < r) (he : (r • (A + L x) - (A + L y)).PosSemidef) :
    (A + L (x + r⁻¹ • (x-y))).PosSemidef := by
  have hd := scale_psd (inv_pos.mpr hr).le (hx.add he)
  have eq : r⁻¹ • ((A + L x) + (r • (A + L x) - (A + L y))) =
      A + L (x + r⁻¹ • (x-y)) := by
    rw [map_add,map_smul,map_sub,smul_add,smul_sub,inv_smul_smul₀ hr.ne',
      smul_add,smul_add,smul_sub]
    abel
  exact eq ▸ hd

theorem direct_exposed {S : Set (Vec k)} (hS : DirectSpectra S)
    (hx : x ∈ S.extremePoints ℝ) : x ∈ S.exposedPoints ℝ := by
  obtain ⟨d,A,L,_,rfl⟩ := hS
  have hA : (A + L x).PosSemidef := hx.1
  obtain ⟨a,U,hr⟩ := exists_res hA.1
  let g := nullSum a U
  let f : Vec k →L[ℝ] ℝ := (-(g.comp L)).toContinuousLinearMap
  have h0 : g (A + L x) = 0 := nullSum_self hr
  have he (v : Vec k) : g (A + L v) = g A - f v := by
    change g (A + L v) = g A - -g (L v)
    rw [map_add,sub_neg_eq_add]
  have hx' : f x = g A := by rw [he] at h0; linarith
  have hmax (v : Vec k) (hv : (A + L v).PosSemidef) : f v ≤ f x := by
    have hn : 0 ≤ g (A + L v) := nullSum_nn a U hv
    rw [he] at hn
    linarith
  rw [mem_exposedPoints_iff_exposed_singleton]
  intro _
  refine ⟨f,Set.ext fun v => ?_⟩
  constructor
  · intro h
    rw [Set.mem_singleton_iff.mp h]
    exact ⟨hA,hmax⟩
  · rintro ⟨hv,hm⟩
    have hv' := hm x hA
    have hle : g (A + L v) ≤ 0 := by rw [he]; linarith
    obtain ⟨r,hp,hd⟩ := dominate_kernel hA hv hr hle
    exact Set.mem_singleton_iff.mpr
      (hx.2 hv (direct_chord hA hp hd) (backtrack (inv_pos.mpr hp) x v)).1

theorem direct_iff_two (hn : 2 ≤ n) (hk : 2 ≤ k) : DirectSpectra (K n k) ↔ n = 2 := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨x,hx,he⟩ := exists_nonexposed (by omega : 3 ≤ n) hk
    exact he (direct_exposed h hx)
  · rintro rfl
    exact direct_two _

end Lift96
