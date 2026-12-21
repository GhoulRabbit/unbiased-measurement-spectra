import Unbiased.Parents

/-! Any positive field of constant normalized trace and affine
conditional means produces a parent with exact depolarized marginals. -/
noncomputable section
namespace Unbiased
open Finset
open scoped ComplexOrder
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  [Fintype D] [DecidableEq D] [Nonempty D]

omit [DecidableEq L] [Nonempty D] [Fintype D] in
theorem affine_sum (P : L → Mat D) (hP : ∑ b, P b = 1) (a b : ℝ) :
    (∑ c, (a • (1:Mat D) + b • P c)) = ((Fintype.card L:ℝ)*a+b) • (1:Mat D) := by
  rw [sum_add_distrib,sum_const,card_univ,← smul_sum,hP,
    ← Nat.cast_smul_eq_nsmul ℝ,smul_smul,add_smul]

omit [Nonempty D] in
theorem pin_marginal [Nonempty L] (x : I) (b : L) (G : Reports I L D) :
    marginal x b (freq (Labels I L) • G) = freq L • pin x b G := by
  rw [pin_as_sum,marginal_smul,← mul_smul,freq_size,one_smul]
  rfl

namespace Measurements
variable (M : Measurements I L D)

theorem identify_affine {G : Reports I L D} (n2 : 2 ≤ Fintype.card L)
    (total : (normalized D).tr (∑ a, G a) = 1)
    (x : I) {a b : ℝ}
    (h : ∀ c, marginal x c G = a • (1:Mat D) + b • M.effect x c) :
    (∑ s, G s) = 1 ∧
    ∀ c, marginal x c G = channel (Fintype.card L) (a+b) (M.effect x c) := by
  have e0 := sum_congr (s₁ := univ) rfl (fun c _ => h c)
  rw [total_marginal,affine_sum _ (M.complete x)] at e0
  rw [e0,map_smul,smul_eq_mul,(normalized D).normalized,mul_one] at total
  have coeff : (1-(a+b)) / ((Fintype.card L:ℝ)-1) = a := by
    have hb : (2:ℝ) ≤ (Fintype.card L:ℝ) := by exact_mod_cast n2
    apply (div_eq_iff (by linarith : (Fintype.card L:ℝ)-1 ≠ 0)).mpr
    linarith
  refine ⟨by rw [e0,total,one_smul],fun c => ?_⟩
  rw [h,channel,coeff,smul_sub,add_smul]
  abel

variable [Nonempty L]

theorem realize_field (n2 : 2 ≤ Fintype.card L) (hk : 2 ≤ Fintype.card I)
    (G : Reports I L D) (pos : ∀ a, (G a).PosSemidef)
    (tr : ∀ a, (normalized D).tr (G a) = 1)
    (aff : ∀ x, AffineMean x (M.effect x) G) :
    let F := freq (Labels I L) • G
    Parent F ∧ ∃ u : I → ℝ, ∀ x b,
      marginal x b F = channel (Fintype.card L) (u x) (M.effect x b) := by
  let F := freq (Labels I L) • G
  have total : (normalized D).tr (∑ a, F a) = 1 := by
    simp only [F,Pi.smul_apply,map_sum,map_smul,smul_eq_mul,tr,mul_one,sum_const,
      card_univ,nsmul_eq_mul]
    rw [mul_comm,freq_size]
  choose a b hab using aff
  have each (x : I) : (∑ s, F s) = 1 ∧
      ∀ c, marginal x c F = channel (Fintype.card L)
        (freq L * a x + freq L * b x) (M.effect x c) := by
    apply M.identify_affine n2 total x
    intro c
    rw [show F = freq (Labels I L) • G from rfl,pin_marginal,
      hab,smul_add,smul_smul,smul_smul]
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  exact ⟨⟨fun a => ps_scale (freq_pos _).le (pos a),(each x).1⟩,_,fun i => (each i).2⟩

end Measurements
end Unbiased
