import Unbiased.MixedSpace

/-! Scalar compressions also hold when the pencil includes the
compressing projection. -/
noncomputable section
namespace Unbiased
open Finset

variable {R : Type*} [Ring R] [Algebra ℝ R]
def ScalarOn (P A : R) : Prop := ∃ c : ℝ, P * A * P = c • P

namespace ScalarOn
variable {P A B : R}

theorem add (h : ScalarOn P A) (g : ScalarOn P B) : ScalarOn P (A+B) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  exact ⟨a+b, by rw [mul_add,add_mul,ha,hb,add_smul]⟩

theorem scale (h : ScalarOn P A) (u : ℝ) : ScalarOn P (u • A) := by
  obtain ⟨a,ha⟩ := h
  exact ⟨u*a,by rw [mul_smul_comm,smul_mul_assoc,ha,smul_smul]⟩

theorem sum {J : Type*} (f : J → R) (S : Finset J)
    (h : ∀ j ∈ S, ScalarOn P (f j)) : ScalarOn P (∑ j ∈ S, f j) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a S ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem join (h : ScalarOn P A) (g : ScalarOn P B) : ScalarOn P (A * P * B) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  exact ⟨a*b,by rw [← mul_assoc,← mul_assoc,ha,smul_mul_assoc,smul_mul_assoc,hb,smul_smul]⟩

theorem insert_power (all : ∀ m : ℕ, ScalarOn P (A^m)) (u : ℝ) (m : ℕ) :
    ScalarOn P ((A+u • P)^m) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simpa only [pow_zero] using all 0
    | succ m =>
      have hd := Step.telescoping (A+u • P) A m
      rw [sub_eq_iff_eq_add'.mp hd]
      refine (all _).add (sum _ _ (fun i hi => ?_))
      rw [add_sub_cancel_left,mul_smul_comm,smul_mul_assoc]
      exact ((all _).join (ih i (mem_range.mp hi))).scale _

theorem filter_power (all : ∀ m : ℕ, ScalarOn P (A^m)) (z : ℝ)
    (t : List ℝ) (m : ℕ) : ScalarOn P (A^m * isolate A z t) := by
  induction t generalizing m with
  | nil => rw [isolate,mul_one]; exact all _
  | cons b t ih =>
    rw [isolate,mul_smul_comm,mul_sub,← mul_assoc,← pow_succ,mul_smul_comm,
      sub_eq_add_neg _ (b • (_:R)),← neg_smul]
    exact ((ih _).add ((ih _).scale _)).scale _

end ScalarOn

namespace Measurements
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [Nonempty L]
  [DecidableEq L] [Fintype D] [Nonempty D] [DecidableEq D] (M : Measurements I L D)

omit [DecidableEq L] in
theorem own_compression (h : M.Algebraic) (hk : 2 ≤ Fintype.card I)
    (w : I → ℝ) (a : Labels I L) (i : I) (m : ℕ) :
    ScalarOn (M.effect i (a i)) (M.pencil w a ^ m) := by
  let P := chooseLabel M.effect a
  have mass : ∀ x, (normalized D).tr (P x) = freq L :=
    fun x => M.trace_outcome h hk x _
  have ext (j : ℕ) : ScalarOn (P i) (weighted P w (univ.erase i) ^ j) :=
    ⟨_,(M.selected_laws h a).external_power _ mass w _ i (notMem_erase _ _) j⟩
  have eq : M.pencil w a = weighted P w (univ.erase i) + w i • P i := by
    rw [pencil,weighted_apply,weighted]
    exact (sum_erase_add _ (fun x => w x • P x) (mem_univ i)).symm
  rw [eq]
  exact ScalarOn.insert_power ext _ _

theorem compress_top (h : M.Algebraic) (hk : 2 ≤ Fintype.card I)
    (w : I → ℝ) (a : Labels I L) (i : I) : ScalarOn (M.effect i (a i)) (M.top w a) := by
  have h0 := ScalarOn.filter_power (M.own_compression h hk w a i)
    (peak L w) (otherRoots L w) 0
  rw [top,isolate_evaluation]
  rwa [pow_zero,one_mul] at h0

end Measurements
end Unbiased
