import Unbiased.AffineMean
import Unbiased.Arbitrary

/-! From squarefree products to the conditional averages of all moments. -/
noncomputable section
namespace Unbiased.Measurements
open Finset
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [Nonempty L]
  [Fintype D] [DecidableEq D] (M : Measurements I L D)

theorem function_laws (h : M.Algebraic) : Laws M.op (freq L) := by
  intro x S hx
  funext a
  rw [Pi.mul_apply,Pi.mul_apply,Pi.smul_apply,eval_W]
  exact M.selected_laws h a x S hx

theorem pin_words (proj : M.Projective) (x : I) (S : Finset I) :
    AffineMean x (M.effect x) (W M.op S) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e0|ne
    · rw [e0,W_empty]; exact AffineMean.one _ _
    rw [W_head _ _ ne]
    refine AffineMean.sum fun y hy => ?_
    have smaller := ih (S.erase y) (erase_ssubset hy)
    by_cases e0 : y = x
    · subst y
      exact smaller.same (proj x)
    apply smaller.other e0 _ (M.complete y)
    intro a b
    rw [eval_W,eval_W]
    exact W_ignore M.effect a y b (S.erase y) (notMem_erase _ _)

theorem pin_num (proj : M.Projective) (x : I) (S : Finset I) :
    AffineMean x (M.effect x) (N M.op (freq L) S) := by
  unfold N conv
  refine AffineMean.sum fun T _ => ?_
  rw [coeffId,mul_smul_comm,mul_one]
  exact (M.pin_words proj x T).smul _

theorem pin_piece (proj : M.Projective) (x : I) (w : I → ℝ) (S : Finset I) (m : ℕ) :
    AffineMean x (M.effect x) (piece M.op (freq L) w S m) := by
  unfold piece
  exact AffineMean.sum fun T _ => (M.pin_num proj x T).smul _

theorem pin_power_piece (h : M.Algebraic) (x : I) (w : I → ℝ) (S : Finset I)
    (k m : ℕ) : AffineMean x (M.effect x)
      (weighted M.op w S ^ k * piece M.op (freq L) w S m) := by
  induction k generalizing m with
  | zero =>
    rw [pow_zero,one_mul]
    exact M.pin_piece (M.algebraic_proj h) x w S m
  | succ k ih =>
    have low := ih 0
    rw [piece_zero,mul_one] at low
    rw [pow_succ,mul_assoc,(M.function_laws h).shift,mul_sub,mul_smul_comm,
      mul_one,sub_eq_add_neg,← neg_smul]
    exact (ih (m+1)).add (low.smul _)

theorem pin_power (h : M.Algebraic) (x : I) (w : I → ℝ) (S : Finset I)
    (k : ℕ) : AffineMean x (M.effect x) (weighted M.op w S ^ k) := by
  have ht := M.pin_power_piece h x w S k 0
  rwa [piece_zero,mul_one] at ht

omit [Fintype I] [DecidableEq I] [Nonempty L] in
theorem weighted_apply (w : I → ℝ) (S : Finset I) (a : Labels I L) :
    weighted M.op w S a = ∑ i ∈ S, w i • M.effect i (a i) := by
  simp only [weighted,Finset.sum_apply,Pi.smul_apply,op,selected]

end Unbiased.Measurements
