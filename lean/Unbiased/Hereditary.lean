import Unbiased.Insertion

/-! Descending from the full cyclic identities to every subtuple. -/
noncomputable section
namespace Unbiased.Measurements
open Finset Function
variable {I L D : Type*} [DecidableEq I] [Fintype L] [Nonempty L]
  [Fintype D] [DecidableEq D] (M : Measurements I L D)

theorem drop_one (J : Finset I) (x y : I) (hxy : x ≠ y) (hy : y ∉ J)
    (h : ∀ a, M.CyclicAt (insert y J) x a) (a : Labels I L) :
    M.CyclicAt J x a := by
  have hh (b : L) := h (update a y b)
  unfold CyclicAt at hh ⊢
  simp only [update_of_ne hxy,card_insert_of_not_mem hy] at hh
  have e := sum_congr (s₁ := univ) rfl (fun b _ => hh b)
  rw [← sum_mul,← mul_sum, sum_const,card_univ] at e
  have hf : (Fintype.card L : ℝ) ≠ 0 := by positivity
  have coeff : (Fintype.card L:ℝ) *
      (((J.card+1).factorial:ℝ) / (Fintype.card L:ℝ)^(J.card+1)) =
      (J.card+1:ℝ) * ((J.card.factorial:ℝ) / (Fintype.card L:ℝ)^J.card) := by
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
    field_simp
    ring
  have g := W_insert M.effect M.complete a y J hy
  unfold chooseLabel at g
  rw [g,mul_smul_comm,smul_mul_assoc, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, coeff,
    mul_smul] at e
  exact (smul_right_injective (Mat D) (show (J.card:ℝ)+1 ≠ 0 by positivity)) e

variable [Fintype I]

theorem hereditary (h : M.Algebraic) (J : Finset I) (x : I)
    (hx : x ∉ J) : ∀ a, M.CyclicAt J x a := by
  revert hx
  refine Finset.strongDownwardInductionOn (n := Fintype.card I) J ?_ (card_le_univ _)
  intro S ih _ hx
  have sub : S ⊆ univ.erase x := by
    intro i hi
    exact mem_erase.mpr ⟨fun e => hx (e ▸ hi),mem_univ _⟩
  by_cases e : S = univ.erase x
  · subst S; exact fun a => h a x
  obtain ⟨y,hy,hout⟩ := (ssubset_iff_of_subset sub).mp
    (Finset.ssubset_iff_subset_ne.mpr ⟨sub,e⟩)
  have nxy := (mem_erase.mp hy).1.symm
  exact M.drop_one S x y nxy hout
    (ih (card_le_univ _) (ssubset_insert hout) (by simp [nxy,hx]))

theorem algebraic_proj (h : M.Algebraic) : M.Projective := by
  intro x b
  have e := M.hereditary h ∅ x (by simp) (fun _ => b)
  simpa [CyclicAt] using e

theorem pair (h : M.Algebraic) (x y : I) (hne : x ≠ y) (a b : L) :
    M.effect x a * M.effect y b * M.effect x a = freq L • M.effect x a := by
  have e := M.hereditary h {y} x (by simpa using hne) (update (fun _ => a) y b)
  unfold CyclicAt at e
  rw [W_head _ _ (singleton_nonempty y)] at e
  simpa [update_of_ne hne,freq] using e

end Unbiased.Measurements
