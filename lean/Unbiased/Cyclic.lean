import Unbiased.Ensemble
import Unbiased.Words
import Mathlib.Data.Nat.Factorial.Basic

/-! Passing from compression powers to the sum of all orders. -/
noncomputable section
open Finset
namespace Unbiased.Ensemble
variable {R S I : Type*} [Ring R] [Algebra ℝ R] [StarRing R]
  [Ring S] [Algebra ℝ S] [StarRing S] [DecidableEq I]
  (F : Ensemble I R)

def removeMap (x : I) : R →+ ℝ where
  toFun Z := F.law.tr (F.P x * Z) - F.law.tr (F.P x) * F.law.tr Z
  map_zero' := by simp
  map_add' := by intro a b; simp only [mul_add, map_add]; abel

def centerMap (x : I) : R →+ R where
  toFun Z := F.P x * Z * F.P x - F.law.tr Z • F.P x
  map_zero' := by simp
  map_add' := by intro a b; simp only [mul_add,add_mul,map_add,add_smul]; abel

theorem remove (J : Finset I) (x : I) (hx : x ∉ J) :
    F.law.tr (F.P x * W F.P J) = F.law.tr (F.P x) * F.law.tr (W F.P J) := by
  refine sub_eq_zero.mp (transfer_block F.P J.card (F.removeMap x) J ?_)
  intro U hu
  exact sub_eq_zero.mpr (F.indep U x (not_mem_mono hu hx) J.card)

theorem center {p : ℕ} (ha : F.Good p) (J : Finset I) (x : I) (hx : x ∉ J)
    (hj : J.card < p) :
    F.P x * W F.P J * F.P x = F.law.tr (W F.P J) • F.P x := by
  refine sub_eq_zero.mp (transfer_block F.P J.card (F.centerMap x) J ?_)
  intro U hu
  exact sub_eq_zero.mpr (ha U x (not_mem_mono hu hx) J.card hj)

theorem sym_trace (q : ℝ) (mass : ∀ x, F.law.tr (F.P x) = q) (J : Finset I) :
    F.law.tr (W F.P J) = (J.card.factorial:ℝ) * q^J.card := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    rcases J.eq_empty_or_nonempty with h|h
    · simp [h,F.law.normalized]
    rw [W_head _ _ h,map_sum]
    have one (x : I) (hx : x ∈ J) :
        F.law.tr (F.P x * W F.P (J.erase x)) =
          q * ((J.card-1).factorial * q^(J.card-1)) := by
      rw [F.remove _ x (not_mem_erase _ _), mass, ih _ (erase_ssubset hx), card_erase_of_mem hx]
    rw [sum_congr rfl one,sum_const,nsmul_eq_mul]
    have hn := card_pos.mpr h
    have e : J.card - 1 + 1 = J.card := by omega
    have fact : J.card.factorial = J.card * (J.card-1).factorial := by
      exact (congrArg Nat.factorial e).symm.trans ((Nat.factorial_succ _).trans (by rw [e]))
    rw [fact,Nat.cast_mul,show q ^ J.card = q^(J.card-1)*q from
      (congrArg (q^·) e).symm.trans (pow_succ _ _)]
    ring

def Cyclic (q : ℝ) (J : Finset I) (x : I) : Prop :=
  F.P x * W F.P J * F.P x = ((J.card.factorial:ℝ) * q^J.card) • F.P x

variable (T : Model S) [StarModule ℝ R] [Fintype I]

theorem to_cyclic (q : ℝ) (mass : ∀ x, F.law.tr (F.P x) = q)
    (hw : F.Weights T) (r : ℕ) (equal : ∀ p < r, F.gap T univ (2*p+2) = 0)
    (J : Finset I) (x : I) (hx : x ∉ J) (hj : J.card < r) : F.Cyclic q J x := by
  rw [Cyclic, F.center (F.recover T hw r equal) J x hx hj,F.sym_trace q mass]

end Unbiased.Ensemble
