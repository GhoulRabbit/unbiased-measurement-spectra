import LiftProof.Critical
/-! The maximal critical point is the sharp lower bound as one weight varies. -/
noncomputable section
namespace Lift96
open Polynomial
variable {n k : ℕ}

def extend (w : Vec k) (b : ℝ) : Vec (k+1) := Fin.snoc (α := fun _ => ℝ) w b

@[simp] theorem extend_last (w : Vec k) (b : ℝ) :
    extend w b (Fin.last k) = b := Fin.snoc_last _ _

@[simp] theorem drop_extend (w : Vec k) (b : ℝ) :
    drop (extend w b) = w := by
  funext i
  simp [drop,extend]

theorem extend_drop (w : Vec (k+1)) : extend (drop w) (w (Fin.last k)) = w :=
  Fin.snoc_init_self w

theorem eval_extend (n : ℕ) (w : Vec k) (b t : ℝ) :
    (rootPoly n (extend w b)).eval t =
      (rootPoly n w).eval t - (b/n) * (derivative (rootPoly n w)).eval t := by
  rw [rootPoly,drop_extend,extend_last,eval_sub,eval_mul,eval_C]

variable [NeZero n] {w : Vec k} {y : ℝ}

theorem critical_pos (hy : IsGreatest (RootSet n (ratio n • w)) y)
    {t : ℝ} (h : y < t) : 0 < (derivative (rootPoly (n+1) w)).eval t := by
  rw [derivative_root,eval_mul,eval_C]
  exact mul_pos (by positivity) (positive_above hy h)

theorem critical_lower (hy : IsGreatest (RootSet n (ratio n • w)) y)
    {a b : ℝ} (ha : IsGreatest (RootSet (n+1) (extend w b)) a) : y ≤ a := by
  by_contra! h
  have hd : (derivative (rootPoly (n+1) w)).eval y = 0 := by
    rw [derivative_root,eval_mul,eval_C,show (rootPoly n (ratio n • w)).eval y = 0 from hy.1,mul_zero]
  have hp := positive_above ha h
  rw [eval_extend,hd,mul_zero,sub_zero] at hp
  obtain ⟨x,r⟩ := has_rec (0 : Vec (n+1)) w
  have hx := greatest_root r
  have hxy : x 0 < y := by
    by_contra! hx'
    have hinc := increasing_tail (Q := rootPoly (n+1) w) (a := y)
      (fun _ ht => critical_pos hy ht)
    have hq := hp.trans_le (hinc (Set.mem_Ici.mpr le_rfl) hx' hx')
    exact (ne_of_gt hq) hx.1
  exact (ne_of_gt (derivative_above hx hxy)) hd

theorem critical_approach (hy : IsGreatest (RootSet n (ratio n • w)) y)
    {t : ℝ} (h : y < t) : ∃ b : ℝ, ∀ a : ℝ,
      IsGreatest (RootSet (n+1) (extend w b)) a → a < t := by
  let Q := rootPoly (n+1) w
  let d := (|Q.eval t|+1) / (derivative Q).eval t
  have hp : 0 < (derivative Q).eval t := critical_pos hy h
  have hd : 0 < d := div_pos (by positivity) hp
  have eq : d * (derivative Q).eval t = |Q.eval t|+1 := div_mul_cancel₀ _ hp.ne'
  refine ⟨-d * ↑(n+1),?_⟩
  intro a ha
  by_contra! hat
  have hinc := increasing_tail (Q := Q) (a := y) (fun _ ht => critical_pos hy ht)
  have hq : Q.eval t ≤ Q.eval a := hinc h.le (h.le.trans hat) hat
  have hm : (derivative Q).eval t ≤ (derivative Q).eval a := by
    unfold Q
    rw [derivative_root,eval_mul,eval_mul,eval_C,eval_C]
    exact mul_le_mul_of_nonneg_left (monotone_above hy h.le (h.le.trans hat) hat) (by positivity)
  have hl : |Q.eval t|+1 ≤ d * (derivative Q).eval a :=
    eq.symm.trans_le (mul_le_mul_of_nonneg_left hm hd.le)
  have hzero := show (rootPoly (n+1) (extend w (-d * ↑(n+1)))).eval a = 0 from ha.1
  rw [eval_extend,mul_div_cancel_right₀ _ (by positivity : (↑(n+1) : ℝ) ≠ 0),
    neg_mul,sub_neg_eq_add] at hzero
  change Q.eval a + d * (derivative Q).eval a = 0 at hzero
  linarith only [hzero,hq,hl,neg_le_abs (Q.eval t)]

end Lift96
