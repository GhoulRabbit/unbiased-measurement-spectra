import Unbiased.FromSpectrum

/-! Inserting one label in every position of an ordered product. -/
noncomputable section
namespace Unbiased
open Finset Function

variable {I L R : Type*} [DecidableEq I] [Ring R]

theorem W_congr {P Q : I → R} (J : Finset I) (h : ∀ i ∈ J, P i = Q i) :
    W P J = W Q J := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    rcases J.eq_empty_or_nonempty with e|ne
    · simp [e]
    rw [W_head P J ne,W_head Q J ne]
    refine sum_congr rfl fun x hx => ?_
    rw [h x hx, ih _ (erase_ssubset hx) (fun _ hu => h _ (mem_of_mem_erase hu))]

def chooseLabel (P : I → L → R) (a : I → L) (x : I) := P x (a x)

theorem W_ignore (P : I → L → R) (a : I → L) (x : I) (b : L)
    (J : Finset I) (hx : x ∉ J) :
    W (chooseLabel P (update a x b)) J = W (chooseLabel P a) J := by
  apply W_congr
  intro y hy
  simp only [chooseLabel, update_of_ne (show y ≠ x from fun e => hx (e ▸ hy))]

variable [Fintype L] [Algebra ℝ R]

theorem W_insert (P : I → L → R) (norm : ∀ i, ∑ b, P i b = 1)
    (a : I → L) (x : I) (J : Finset I) (hx : x ∉ J) :
    (∑ b, W (chooseLabel P (update a x b)) (insert x J)) =
      ((J.card:ℝ)+1) • W (chooseLabel P a) J := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    simp_rw [W_head _ (insert x J) (insert_nonempty x J),sum_insert hx,erase_insert hx,
      W_ignore P a x _ J hx]
    rw [sum_add_distrib,← sum_mul]
    have fst : (∑ b, chooseLabel P (update a x b) x) = 1 := by
      simp only [chooseLabel,update_self,norm]
    rw [fst,one_mul,sum_comm]
    have steps (y : I) (hy : y ∈ J) :
        (∑ b, chooseLabel P (update a x b) y *
          W (chooseLabel P (update a x b)) ((insert x J).erase y)) =
        (J.card:ℝ) • (chooseLabel P a y * W (chooseLabel P a) (J.erase y)) := by
      have hne : y ≠ x := fun e => hx (e ▸ hy)
      have same (b : L) : chooseLabel P (update a x b) y = chooseLabel P a y := by
        simp only [chooseLabel,update_of_ne hne]
      have hc : ((J.erase y).card : ℝ) + 1 = J.card := by
        exact_mod_cast card_erase_add_one hy
      simp_rw [same,erase_insert_of_ne (Ne.symm hne)]
      rw [← mul_sum, ih _ (erase_ssubset hy) (not_mem_mono (erase_subset _ _) hx),
        hc, mul_smul_comm]
    rw [sum_congr rfl steps,← smul_sum,add_smul,one_smul,add_comm]
    rcases J.eq_empty_or_nonempty with e|ne
    · simp [e]
    · rw [← W_head _ _ ne]

end Unbiased
