import LiftProof.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Reducing the degree by differentiation and the final interval of positivity. -/
noncomputable section
namespace Lift96
open Polynomial Finset Unbiased
variable {n k : ℕ}

def ratio (n : ℕ) : ℝ := (n : ℝ) / (n+1 : ℝ)

theorem ratio_pos (n : ℕ) [NeZero n] : 0 < ratio n :=
  div_pos (Nat.cast_pos.mpr (NeZero.pos _)) (by positivity)

theorem derivative_root (n : ℕ) [NeZero n] (w : Vec k) :
    derivative (rootPoly (n+1) w) =
      C ((n:ℝ)+1) * rootPoly n (ratio n • w) := by
  induction k with
  | zero => rw [rootPoly,rootPoly,derivative_X_pow,Nat.add_sub_cancel,Nat.cast_succ]
  | succ k ih =>
    have hn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
    have e : (ratio n • w) (Fin.last k) / (n:ℝ) = w (Fin.last k) / ↑(n+1) := by
      rw [Pi.smul_apply,smul_eq_mul,ratio,Nat.cast_succ]
      field_simp
      ring
    have h : drop (ratio n • w) = ratio n • drop w := rfl
    rw [rootPoly,derivative_sub,derivative_C_mul,ih,derivative_C_mul,
      rootPoly,h,e,mul_sub,mul_left_comm (C (w (Fin.last k) / ↑(n+1)))]

theorem above_all {w : Vec k} {a t : ℝ} {x : Vec n}
    (r : Rec 0 w x) (ha : IsGreatest (RootSet n w) a) (ht : a < t) (i : Fin n) :
    x i < t :=
  lt_of_le_of_lt (ha.2 (show x i ∈ RootSet n w from (roots_by_index r _).mpr ⟨i,rfl⟩)) ht

theorem positive_above {w : Vec k} {a t : ℝ}
    (ha : IsGreatest (RootSet n w) a) (ht : a < t) :
    0 < (rootPoly n w).eval t := by
  obtain ⟨x,r⟩ := has_rec (0 : Vec n) w
  rw [r.char_eq,diag_polynomial,eval_prod]
  exact prod_pos fun i _ => by
    rw [eval_sub,eval_X,eval_C]
    exact sub_pos.mpr (above_all r ha ht i)

theorem derivative_above [NeZero n] {w : Vec k} {a t : ℝ}
    (ha : IsGreatest (RootSet n w) a) (ht : a < t) :
    0 < (derivative (rootPoly n w)).eval t := by
  obtain ⟨x,r⟩ := has_rec (0 : Vec n) w
  rw [r.char_eq,deriv_diagonal,eval_finset_sum]
  refine sum_pos ?_ univ_nonempty
  intro i _
  rw [eval_prod]
  exact prod_pos fun j _ => by
    rw [eval_sub,eval_X,eval_C]
    exact sub_pos.mpr (above_all r ha ht j)

theorem monotone_above {w : Vec k} {a : ℝ}
    (ha : IsGreatest (RootSet n w) a) :
    MonotoneOn (fun t => (rootPoly n w).eval t) (Set.Ici a) := by
  obtain ⟨x,r⟩ := has_rec (0 : Vec n) w
  intro t ht s _ h
  simp only [r.char_eq,diag_polynomial,eval_prod,eval_sub,eval_X,eval_C]
  refine prod_le_prod ?_ fun i _ => sub_le_sub_right h (x i)
  intro i _
  exact sub_nonneg.mpr ((ha.2 (show x i ∈ RootSet n w from
    (roots_by_index r _).mpr ⟨i,rfl⟩)).trans ht)

theorem increasing_tail {Q : ℝ[X]} {a : ℝ}
    (h : ∀ t, a < t → 0 < (derivative Q).eval t) :
    MonotoneOn (fun t => Q.eval t) (Set.Ici a) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici a)
    (f' := fun t => (derivative Q).eval t)
  · exact fun t _ => (Q.hasDerivAt t).continuousAt.continuousWithinAt
  · exact fun t _ => (Q.hasDerivAt t).hasDerivWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    exact (h _ ht).le

end Lift96
