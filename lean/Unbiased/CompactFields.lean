import Unbiased.Parents
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Matrix.Order

/-! A common compactness argument for parents and individual states.
Normalize the total trace, then work on the bounded set of Gram
factors. -/
noncomputable section
namespace Unbiased
open Finset
open scoped ComplexOrder

variable {Ω D : Type*} [Fintype D] [DecidableEq D] [Nonempty D] [Fintype Ω]

omit [Nonempty D] [DecidableEq D] in
theorem gram_bound (M : Mat D) (i j : D) :
    Complex.normSq (M i j) ≤ (star M * M).trace.re := by
  rw [trace_gram]
  exact (single_le_sum (f := fun l => Complex.normSq (M l j))
    (fun _ _ => Complex.normSq_nonneg _) (mem_univ i)).trans
    (single_le_sum (f := fun r => ∑ l, Complex.normSq (M l r))
      (fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _) (mem_univ j))

def gram (M : Ω → Mat D) (a : Ω) := star (M a) * M a

omit [DecidableEq D] [Nonempty D] [Fintype Ω] in
theorem gram_cts : Continuous (gram : (Ω → Mat D) → Ω → Mat D) := by
  exact continuous_pi fun a => (continuous_apply a).star.matrix_mul (continuous_apply a)

omit [Fintype Ω] in
theorem norm_cts : Continuous (normalized D).tr := by
  exact continuous_const.mul (Complex.continuous_re.comp continuous_id.matrix_trace)

theorem gram_control (M : Ω → Mat D) (h : (normalized D).tr (∑ a, gram M a) = 1)
    (a : Ω) (i j : D) : ‖M a i j‖ ≤ (Fintype.card D:ℝ)+1 := by
  rw [normalized_apply,Matrix.trace_sum,Complex.re_sum] at h
  have size : ∑ b, (gram M b).trace.re = (Fintype.card D:ℝ) :=
    mul_left_cancel₀ (freq_pos D).ne' (h.trans (freq_size D).symm)
  have nonneg (b : Ω) : 0 ≤ (gram M b).trace.re := by
    rw [gram,trace_gram]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have single := single_le_sum (f := fun b => (gram M b).trace.re)
    (fun b _ => nonneg b) (mem_univ a)
  have entry := (gram_bound (M a) i j).trans (single.trans_eq size)
  rw [Complex.normSq_eq_norm_sq] at entry
  nlinarith [sq_nonneg (‖M a i j‖ - 1/2)]

theorem gram_compact :
    IsCompact {M : Ω → Mat D | (normalized D).tr (∑ a, gram M a) = 1} := by
  let K := Metric.closedBall (0:ℂ) ((Fintype.card D:ℝ)+1)
  have hk : IsCompact K := isCompact_closedBall _ _
  let B : Set (Ω → Mat D) :=
    Set.univ.pi (fun _ : Ω => Set.univ.pi (fun _ : D => Set.univ.pi (fun _ : D => K)))
  have hb : IsCompact B := isCompact_univ_pi fun _ =>
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => hk
  apply hb.of_isClosed_subset
  · exact isClosed_eq (norm_cts.comp
      (continuous_finsetSum _ fun a _ => (continuous_apply a).comp gram_cts)) continuous_const
  · intro M hm a _ i _ j _
    exact Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact gram_control M hm a i j)

open scoped MatrixOrder Matrix.Norms.Operator in
theorem fields_compact :
    IsCompact {F : Ω → Mat D | (∀ a, (F a).PosSemidef) ∧
      (normalized D).tr (∑ a, F a) = 1} := by
  have e0 : {F : Ω → Mat D | (∀ a, (F a).PosSemidef) ∧
        (normalized D).tr (∑ a, F a) = 1} =
      gram '' {M : Ω → Mat D | (normalized D).tr (∑ a, gram M a) = 1} := by
    ext F
    constructor
    · rintro ⟨hp,hs⟩
      choose M hm using fun a => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hp a).nonneg
      have e1 : gram M = F := funext fun i => (hm i).symm
      exact ⟨M,by change (normalized D).tr (∑ a, gram M a) = 1; rwa [e1],e1⟩
    · rintro ⟨M,hm,rfl⟩
      exact ⟨fun i => Matrix.posSemidef_conjTranspose_mul_self _,hm⟩
  rw [e0]
  exact gram_compact.image gram_cts

end Unbiased
