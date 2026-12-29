import Unbiased.PinnedMean
import Unbiased.Insertion

/-! A conditional average in the real span of the identity and the
pinned effect, with coefficients independent of the label. -/
noncomputable section
namespace Unbiased
open Finset Function
variable {I L R : Type*} [Fintype I] [DecidableEq I] [Fintype L]
  [Nonempty L] [Ring R] [Algebra ℝ R]

def AffineMean (x : I) (E : L → R) (F : Labels I L → R) : Prop :=
  ∃ u v : ℝ, ∀ b : L, pin x b F = u • (1:R) + v • E b

namespace AffineMean
variable {x : I} {E : L → R} {F G : Labels I L → R}

theorem one (x : I) (E : L → R) : AffineMean x E 1 := by
  refine ⟨1,0,fun b => ?_⟩
  simpa only [one_smul,zero_smul,add_zero] using!
    (pin_const x b (1:R))

omit [Nonempty L] in
theorem zero (x : I) (E : L → R) : AffineMean x E 0 := by
  exact ⟨0,0,fun b => by simp⟩

omit [Nonempty L] in
theorem add (h : AffineMean x E F) (k : AffineMean x E G) :
    AffineMean x E (F+G) := by
  obtain ⟨a,b,h⟩ := h
  obtain ⟨c,d,k⟩ := k
  exact ⟨a+c,b+d,fun j => by rw [map_add,h,k,add_smul,add_smul]; abel⟩

omit [Nonempty L] in
theorem smul (h : AffineMean x E F) (c : ℝ) : AffineMean x E (c • F) := by
  obtain ⟨a,b,h⟩ := h
  exact ⟨c*a,c*b,fun j => by rw [map_smul,h,smul_add,smul_smul,smul_smul]⟩

omit [Nonempty L] in
theorem sum {α : Type*} {T : Finset α} {f : α → Labels I L → R}
    (h : ∀ y ∈ T, AffineMean x E (f y)) : AffineMean x E (∑ y ∈ T, f y) := by
  classical
  induction T using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero _ _
  | @insert a S ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

omit [Nonempty L] in
theorem same (h : AffineMean x E F) (sq : ∀ a, E a * E a = E a) :
    AffineMean x E ((fun a => E (a x)) * F) := by
  obtain ⟨a,b,h⟩ := h
  refine ⟨0,a+b,fun j => ?_⟩
  have f : pin x j ((fun a => E (a x)) * F) = E j * pin x j F := by
    simp only [pin_apply,mean_apply,Pi.mul_apply,update_self,← mul_sum,mul_smul_comm]
  rw [f,h,mul_add,mul_smul_comm,mul_smul_comm,mul_one,sq,zero_smul,zero_add,add_smul]

theorem other (h : AffineMean x E F) {y : I} (hne : y ≠ x)
    (P : L → R) (norm : ∑ b, P b = 1)
    (inv : ∀ a b, F (update a y b) = F a) :
    AffineMean x E ((fun a => P (a y)) * F) := by
  obtain ⟨a,b,h⟩ := h
  refine ⟨freq L*a,freq L*b,fun j => ?_⟩
  have fixed (c : Labels I L) (k : L) :
      F (update (update c y k) x j) = F (update c x j) := by
    rw [update_comm hne,inv]
  have f : pin x j ((fun a => P (a y)) * F) = freq L • pin x j F := by
    simp only [pin_apply,Pi.mul_apply,update_of_ne hne]
    exact factor_mean y P norm (fun c => F (update c x j)) fixed
  rw [f,h,smul_add,smul_smul,smul_smul]

end AffineMean
end Unbiased
