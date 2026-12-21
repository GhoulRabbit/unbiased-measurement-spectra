import Unbiased.CompactFields
import Unbiased.Signed
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation

/-! Closedness via the image of the compact parent space, followed by
a finite-dimensional separation lemma in coordinates. -/
noncomputable section
namespace Unbiased
open Finset
open scoped ComplexOrder

variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  [Fintype D] [DecidableEq D] [Nonempty D]

omit [DecidableEq L] in
theorem compact_parents : IsCompact {G : Reports I L D | Parent G} := by
  let B := {F : Reports I L D | (∀ a, (F a).PosSemidef) ∧
    (normalized D).tr (∑ a, F a) = 1}
  have eq : {G : Reports I L D | Parent G} =
      B ∩ {G : Reports I L D | (∑ a, G a) = 1} := by
    ext G
    exact ⟨fun h => ⟨⟨h.positive,by rw [h.total,(normalized D).normalized]⟩,h.total⟩,
      fun h => ⟨h.1.1,h.2⟩⟩
  rw [eq]
  exact fields_compact.inter_right (isClosed_eq
    (continuous_finset_sum _ (fun a _ => continuous_apply a)) continuous_const)

omit [DecidableEq L] [Nonempty D] in
theorem Parent.combine {F G : Reports I L D} (f : Parent F) (g : Parent G)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (eq : a+b=1) :
    Parent (a • F + b • G) := by
  refine ⟨fun t => (ps_scale ha (f.positive t)).add (ps_scale hb (g.positive t)),?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,sum_add_distrib,← smul_sum,
    f.total,g.total,← add_smul,eq,one_smul]

namespace Measurements
variable (M : Measurements I L D)

theorem closed_exact : IsClosed {u | M.Exact u} := by
  let m (G : Reports I L D) (x : I) (b : L) := marginal x b G
  let c (u : I → ℝ) (x : I) (b : L) := channel (Fintype.card L) (u x) (M.effect x b)
  have cm : Continuous m := continuous_pi fun x => continuous_pi fun b =>
    continuous_finset_sum _ fun a _ => continuous_apply a
  have cc : Continuous c := by
    refine continuous_pi fun x => continuous_pi fun b => ?_
    exact ((continuous_apply x).smul continuous_const).add
      (((continuous_const.sub (continuous_apply x)).div_const _).smul continuous_const)
  have eq : {u | M.Exact u} = c ⁻¹' (m '' {G | Parent G}) := by
    ext u
    exact ⟨fun ⟨G,p,e⟩ => ⟨G,p,funext fun x => funext (e x)⟩,
       fun ⟨G,p,e⟩ => ⟨G,p,fun x b => congrFun (congrFun e x) b⟩⟩
  rw [eq]
  exact (compact_parents.image cm).isClosed.preimage cc

omit [Nonempty D] in
theorem convex_exact : Convex ℝ {u | M.Exact u} := by
  rintro u ⟨F,f,hu⟩ v ⟨G,g,hv⟩ a b ha hb he
  refine ⟨_,f.combine g ha hb he, fun x c => ?_⟩
  rw [marginal_add,marginal_smul,marginal_smul,hu,hv, Pi.add_apply,
    Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,channel_mix _ _ _ _ _ _ he]

end Measurements

theorem by_support {S : Set (I → ℝ)} (hs : IsClosed S) (hc : Convex ℝ S)
    {u : I → ℝ} (test : ∀ w : I → ℝ, ∃ v ∈ S, (∑ i, w i * u i) ≤ ∑ i, w i * v i) :
    u ∈ S := by
  by_contra hn
  obtain ⟨f,r,h1,h2⟩ := geometric_hahn_banach_closed_point hc hs hn
  let basis (i : I) (j : I) : ℝ := if i = j then 1 else 0
  let w (i : I) := f (basis i)
  have coord (a : I → ℝ) : f a = ∑ i, w i * a i := by
    have rep : (∑ i, a i • basis i) = a := by
      funext i
      simp [sum_apply,basis]
    calc
      _ = f (∑ i, a i • basis i) := by rw [rep]
      _ = _ := by
        rw [map_sum]
        exact sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]
  obtain ⟨v,hv,ineq⟩ := test w
  rw [← coord,← coord] at ineq
  exact (not_lt_of_ge ineq) ((h1 v hv).trans h2)

end Unbiased
