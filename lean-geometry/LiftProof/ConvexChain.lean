import LiftProof.Compact
/-! Convexity is joint in the density matrices and the diagonal caps. -/
noncomputable section
open Matrix Finset
namespace Lift96
variable {n k : ℕ} {a b : ℝ} {X Y : Mat n} {d e : Vec n}

theorem scale_psd (ha : 0 ≤ a) (hx : X.PosSemidef) : (a • X).PosSemidef := by
  refine ⟨?_,fun v => ?_⟩
  · rw [IsHermitian,conjTranspose_smul, star_trivial, hx.1.eq]
  · rw [Matrix.smul_mulVec_assoc,dotProduct_smul,smul_eq_mul]
    exact mul_nonneg ha (hx.2 v)

theorem both_density (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1)
    (hx : Density X) (hy : Density Y) : Density (a • X + b • Y) := by
  refine ⟨(scale_psd ha hx.1).add (scale_psd hb hy.1),?_⟩
  rw [trace_add,trace_smul,trace_smul,hx.2,hy.2,smul_eq_mul,smul_eq_mul,
    mul_one,mul_one,he]

theorem initial_mix (x y : Vec n) (a b : ℝ) (t : ℕ) :
    initial (a • x + b • y) t = a * initial x t + b * initial y t := by
  unfold initial
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : i.val < t <;> simp [h]

theorem hit_mix (X Y : Mat n) (a b : ℝ) :
    hit (a • X + b • Y) = a * hit X + b * hit Y := by
  simp only [hit,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    sum_add_distrib,← mul_sum]
  ring

theorem perm_mix (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1)
    (hx : Permitted X d) (hy : Permitted Y e) :
    Permitted (a • X + b • Y) (a • d + b • e) := by
  have h := both_density ha hb he hx.1 hy.1
  refine ⟨h,?_,rotate_test.mpr ⟨h.1.1,?_,?_⟩⟩
  · intro i j hij
    exact add_le_add (mul_le_mul_of_nonneg_left (hx.2.1 hij) ha)
      (mul_le_mul_of_nonneg_left (hy.2.1 hij) hb)
  · have tx := (rotate_test.mp hx.2.2).2.1
    have ty := (rotate_test.mp hy.2.2).2.1
    rw [trace_add,trace_smul,trace_smul,tx,ty]
    simp only [Pi.add_apply,Pi.smul_apply,sum_add_distrib,smul_eq_mul,← mul_sum]
  · intro R hr t
    have tx := (rotate_test.mp hx.2.2).2.2 R hr t
    have ty := (rotate_test.mp hy.2.2).2.2 R hr t
    rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.smul_mul,diag_add,diag_smul,diag_smul,initial_mix,initial_mix]
    exact add_le_add (mul_le_mul_of_nonneg_left tx ha) (mul_le_mul_of_nonneg_left ty hb)

theorem chain_mix (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1) {u v : Vec k}
    (h : Chain d u) (g : Chain e v) : Chain (a • d + b • e) (a • u + b • v) := by
  induction k generalizing d e with
  | zero => trivial
  | succ k ih =>
    obtain ⟨X,hx,h1,hprev⟩ := h
    obtain ⟨Y,hy,h2,gprev⟩ := g
    refine ⟨_,perm_mix ha hb he hx hy,?_,?_⟩
    · rw [hit_mix,h1,h2]; rfl
    · exact ih hprev gprev

theorem chain_convex (d : Vec n) (k : ℕ) : Convex ℝ {u : Vec k | Chain d u} := by
  intro u hu v hv a b ha hb he
  have e := chain_mix ha hb he (show Chain d u from hu) (show Chain d v from hv)
  rwa [← add_smul,he,one_smul] at e

end Lift96
