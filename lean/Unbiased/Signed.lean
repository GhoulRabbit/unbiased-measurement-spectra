import Unbiased.Realize

/-! Sharp supporting inequalities valid without a sign restriction
on the weights. -/
noncomputable section
namespace Unbiased
open Finset
open scoped ComplexOrder
variable {D : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
theorem supporting_bound {A T : Mat D} {z : ℝ} (h : (z • (1:Mat D) - A).PosSemidef)
    (pos : T.PosSemidef) : (normalized D).tr (A*T) ≤ z * (normalized D).tr T := by
  have hb := (overlap h pos).1
  rwa [sub_mul,smul_mul_assoc,one_mul,map_sub,map_smul,smul_eq_mul,sub_nonneg] at hb

namespace Measurements
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  [Nonempty L] (M : Measurements I L D)

theorem score_bound (h : M.Algebraic) (hk : 2 ≤ Fintype.card I)
    {G : Reports I L D} (hp : Parent G) (w : I → ℝ) :
    ∑ i, w i * M.score G i ≤ peak L w := by
  rw [score_pencil]
  calc
    _ ≤ ∑ a, peak L w * (normalized D).tr (G a) :=
      sum_le_sum fun a _ => supporting_bound (M.top_spec h hk w a).upper (hp.positive a)
    _ = _ := by rw [← mul_sum,← map_sum,hp.total,(normalized D).normalized,mul_one]

theorem exact_bound (h : M.Algebraic) (hk : 2 ≤ Fintype.card I) {u : I → ℝ}
    (he : M.Exact u) (w : I → ℝ) : ∑ i, w i * u i ≤ peak L w := by
  obtain ⟨G,hG,hu⟩ := he
  rw [← M.exact_score (M.algebraic_proj h) hu]
  exact M.score_bound h hk hG w

theorem sharp (h : M.Algebraic) (hk : 2 ≤ Fintype.card I)
    (n2 : 2 ≤ Fintype.card L) (w : I → ℝ) (a : Labels I L) :
    let α := (normalized D).tr (M.top w a)
    let G := freq (Labels I L) • (α⁻¹ • M.top w)
    Parent G ∧ (∀ x b, marginal x b G =
        channel (Fintype.card L) (M.score G x) (M.effect x b)) ∧
      ∑ i, w i * M.score G i = peak L w := by
  let α := (normalized D).tr (M.top w a)
  have ha : 0 < α := tr_pos_of_ps (M.top_spec h hk w a).positive
    (M.top_spec h hk w a).nonzero
  let F := α⁻¹ • M.top w
  let G := freq (Labels I L) • F
  have pos (s : Labels I L) : (F s).PosSemidef :=
    ps_scale (inv_nonneg.mpr ha.le) (M.top_spec h hk w s).positive
  have tr (s : Labels I L) : (normalized D).tr (F s) = 1 := by
    rw [show F s = α⁻¹ • M.top w s from rfl,map_smul,smul_eq_mul,
      M.top_mass h hk w s a]
    exact inv_mul_cancel₀ ha.ne'
  obtain ⟨parent,u,hu⟩ := M.realize_field n2 hk F pos tr
    (fun x => (M.pin_isolate h x w univ (peak L w) (otherRoots L w)).smul _)
  have exact_m : M.score G = u := M.exact_score (M.algebraic_proj h) hu
  refine ⟨parent,?_,?_⟩
  · change ∀ x b, marginal x b G = channel _ (M.score G x) _
    rwa [exact_m]
  · change ∑ i, w i * M.score G i = _
    have eig (s : Labels I L) : M.pencil w s * G s = peak L w • G s := by
      change M.pencil w s * (freq (Labels I L) • (α⁻¹ • M.top w s)) =
        peak L w • (freq (Labels I L) • (α⁻¹ • M.top w s))
      rw [mul_smul_comm,mul_smul_comm,(M.top_spec h hk w s).eigen]
      rw [smul_comm (peak L w) (freq _),smul_comm (peak L w) α⁻¹]
    rw [score_pencil,← map_sum,sum_congr rfl (fun s _ => eig s),← smul_sum,parent.total,
      map_smul,smul_eq_mul,(normalized D).normalized,mul_one]

theorem attained (h : M.Algebraic) (hk : 2 ≤ Fintype.card I)
    (n2 : 2 ≤ Fintype.card L) (w : I → ℝ) :
    ∃ u : I → ℝ, M.Exact u ∧ ∑ i, w i * u i = peak L w := by
  obtain ⟨a⟩ := (inferInstance : Nonempty (Labels I L))
  obtain ⟨par,ex,z⟩ := M.sharp h hk n2 w a
  exact ⟨_,⟨_,par,ex⟩,z⟩

end Measurements
end Unbiased
