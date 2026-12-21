import Unbiased.Positivity
import Unbiased.Cyclic

/-! Comparing the second moments with the concrete reference system. -/
noncomputable section
namespace Unbiased
open Finset

variable {R : Type*} [Ring R] [Algebra ℝ R] [StarRing R]

theorem Step.after_first (s : Step R) :
    s.law.tr ((s.A+s.P)^1) = s.m 1 + s.w := by
  simp only [pow_one, map_add, Step.m, Step.w]

theorem Step.after_second (s : Step R) :
    s.law.tr ((s.A+s.P)^2) = s.m 2 + 2*s.w*s.m 1 + s.w := by
  have e := s.indep 1
  rw [pow_one] at e
  rw [pow_two,mul_add,add_mul,add_mul,map_add,map_add,map_add,s.law.cyclic s.A s.P,e,s.proj]
  simp only [Step.m,Step.w,pow_two,pow_one]
  ring

variable (L : Type*) [DecidableEq L] [Fintype L] [Nonempty L]

theorem model_first (j : ℕ) : ((standardModel L).atStep j).m 1 = j * freq L := by
  induction j with
  | zero => simp [Model.start]
  | succ j ih =>
    rw [Model.transfer, Step.after_first,model_weight,ih,Nat.cast_succ,add_mul,one_mul]

theorem model_second (j : ℕ) :
    ((standardModel L).atStep (j+1)).m 2 =
      ((standardModel L).atStep j).m 2 + 2 * freq L * (j * freq L) + freq L := by
  rw [Model.transfer,Step.after_second,model_first,model_weight]

namespace Measurements
variable {L} {I D : Type*} [DecidableEq I] [Fintype I]
  [Fintype D] [DecidableEq D] [Nonempty D] (M : Measurements I L D)

theorem exact_deficit (J : Finset I) :
    ((standardModel L).atStep J.card).m 2 - (law I L D).tr (M.sumAt J ^ 2) =
      ∑ x ∈ J, M.deficit x := by
  induction J using Finset.induction_on with
  | empty => simp [sumAt,Model.start]
  | @insert x J hx ih =>
    rw [card_insert_of_not_mem hx,model_second,M.second J x hx,sum_insert hx,← ih]
    ring

def Moment (m : ℕ) : Prop :=
  (law I L D).tr (M.sumAt univ ^ m) =
    freq L * (powerSum (target (Fintype.card L) (Fintype.card I)) m).re

def Projective : Prop := ∀ x b, M.effect x b * M.effect x b = M.effect x b

theorem from_second (h : M.Moment 2) : M.Projective := by
  have e := M.exact_deficit univ
  rw [card_univ,model_m, h,sub_self,eq_comm] at e
  exact fun x => M.projection x
    ((sum_eq_zero_iff_of_nonneg (fun i _ => M.deficit_pos i)).mp e x (mem_univ x))

def family (h : M.Projective) : Ensemble I (Labels I L → Mat D) where
  law := law I L D
  P := M.op
  symm := M.hermitian
  proj x := by
    funext a
    exact h x (a x)
  indep J x hx k := by
    change (law I L D).tr (M.op x * M.sumAt J ^ k) =
      (law I L D).tr (M.op x) * (law I L D).tr (M.sumAt J ^ k)
    rw [M.independence J x hx, M.mass]

theorem family_weights (h : M.Projective) : (M.family h).Weights (standardModel L) := by
  intro J x _
  exact (M.mass x).trans (model_weight L J.card).symm

theorem family_gap (h : M.Projective) {m : ℕ} (hm : M.Moment m) :
    (M.family h).gap (standardModel L) univ m = 0 := by
  rw [Ensemble.gap, card_univ, model_m]
  exact sub_eq_zero.mpr hm

end Measurements
end Unbiased
