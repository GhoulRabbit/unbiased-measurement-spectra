import Unbiased.Second

/-! The averaged even moments imply the cyclic identities, with arbitrary
positive measurement effects as inputs. -/
noncomputable section
namespace Unbiased
open Finset

variable {I Ω R : Type*} [DecidableEq I] [Ring R]
theorem eval_block (P : I → Ω → R) (ω : Ω) (m : ℕ) (J : Finset I) :
    block P m J ω = block (fun i => P i ω) m J := by
  induction m generalizing J with
  | zero => by_cases h : J = ∅ <;> simp [block,h]
  | succ m ih => simp only [block,Finset.sum_apply,Pi.mul_apply,Pi.add_apply,ih]

theorem eval_W (P : I → Ω → R) (ω : Ω) (J : Finset I) :
    W P J ω = W (fun i => P i ω) J := eval_block _ _ _ _

namespace Measurements
variable {L D : Type*} [Fintype I] [Fintype L] [Nonempty L] [DecidableEq L]
  [Fintype D] [DecidableEq D] [Nonempty D] (M : Measurements I L D)

def CyclicAt (J : Finset I) (x : I) (a : Labels I L) : Prop :=
  M.effect x (a x) * W (fun i => M.effect i (a i)) J * M.effect x (a x) =
    ((J.card.factorial:ℝ) / (Fintype.card L : ℝ)^J.card) • M.effect x (a x)

def Algebraic : Prop := ∀ (a : Labels I L) (x : I), M.CyclicAt (univ.erase x) x a

def EvenTest (r : ℕ) : Prop := ∀ p < r, M.Moment (2*p+2)

/-- Using the first r even moments recovers every cyclic relation of
size at most r, even if the tuple has many more settings. -/
theorem truncated {r : ℕ} (tests : M.EvenTest r)
    (J : Finset I) (x : I) (hx : x ∉ J) (hj : J.card < r)
    (a : Labels I L) : M.CyclicAt J x a := by
  have hp := M.from_second (tests 0 (by omega))
  have h := (M.family hp).to_cyclic (standardModel L) (freq L) M.mass
    (M.family_weights hp) r (fun p h => M.family_gap hp (tests p h)) J x hx hj
  have z := congrFun h a
  rw [Pi.mul_apply, Pi.mul_apply,eval_W,Pi.smul_apply,freq,inv_pow, ← div_eq_mul_inv] at z
  exact z

theorem even_to_algebraic (tests : M.EvenTest (Fintype.card I)) : M.Algebraic := by
  intro a x
  have h : (univ.erase x).card < Fintype.card I :=
    (card_erase_lt_of_mem (mem_univ x)).trans_eq card_univ
  exact M.truncated tests _ _ (notMem_erase _ _) h a

end Measurements
end Unbiased
