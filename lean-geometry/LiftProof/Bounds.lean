import LiftProof.Sections
import LiftProof.Form
/-! Coordinate bounds and the common central extension. -/
noncomputable section
namespace Lift96
open Matrix Finset Polynomial
variable {k n : ℕ}

theorem hit_nonneg {X : Mat n} (hx : X.PosSemidef) : 0 ≤ hit X := by
  have h := hx.dotProduct_mulVec_nonneg (fun _ => (1:ℝ))
  simp [dotProduct,mulVec] at h
  rw [hit,sum_comm]
  exact mul_nonneg (by positivity) h

theorem body_nonneg [NeZero n] {u : Vec k} (h : Body n u) (i : Fin k) : 0 ≤ u i := by
  obtain ⟨M,hM⟩ := chain_indexed.mp ((body_chain _).mp h)
  rw [← (hM i).2]
  exact hit_nonneg (hM i).1.1.1

theorem body_convex (n k : ℕ) [NeZero n] : Convex ℝ {u : Vec k | Body n u} := by
  simp_rw [body_chain]
  exact chain_convex _ _

theorem body_closed (n k : ℕ) [NeZero n] : IsClosed {u : Vec k | Body n u} := by
  simp_rw [body_chain]
  exact (closed_chain n k).preimage (continuous_const.prodMk continuous_id)

theorem extend_center [NeZero n] {u : Vec k} (h : Body n u) :
    Body n (extend u (n:ℝ)⁻¹) := by
  have hn := apex_prob n
  have hd : Density (diagonal (apex n)) := by
    refine ⟨posSemidef_diagonal_iff.mpr hn.2.1,?_⟩
    simpa [Matrix.trace] using hn.2.2
  have hp := permitted_apex hd (by simpa using hn.1)
  apply rec_test
  refine ⟨_,hp,?_,?_⟩
  · simp [hit,diagonal_apply,hn.2.2]
  · rw [diag_diagonal,drop_extend]
    exact (body_chain _).mp h

def center (n k : ℕ) : Vec k := fun _ => (n:ℝ)⁻¹

theorem body_center (n k : ℕ) [NeZero n] : Body n (center n k) := by
  induction k with
  | zero => exact rec_test (show Chain (apex n) (center n 0) from trivial)
  | succ k ih =>
    have e : extend (center n k) (n:ℝ)⁻¹ = center n (k+1) :=
      extend_drop (center n (k+1))
    exact e ▸ extend_center ih

theorem top_above_prefix (n : ℕ) [NeZero n] (w : Vec k) (s : ℝ) {a : ℝ}
    (ha : IsGreatest (RootSet n (extend w s)) a) :
    ∃ b, IsGreatest (RootSet n w) b ∧ b + s * (n:ℝ)⁻¹ ≤ a := by
  obtain ⟨v,hv,hb,_⟩ := root_support (n:=n) w
  refine ⟨_,hb,?_⟩
  have h := extend_center (rec_test hv) _ _ ha
  rw [score_step,drop_extend,drop_extend,extend_last,extend_last] at h
  exact h

theorem score_add (w u v : Vec k) : score w (u+v) = score w u + score w v := by
  simp [score,mul_add,sum_add_distrib]

theorem score_smul (w v : Vec k) (a : ℝ) : score w (a • v) = a * score w v := by
  simp only [score,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

def penalty (J : Finset (Fin k)) : Vec k := fun i => if i ∈ J then -1 else 0

theorem score_penalty (J : Finset (Fin k)) (u : Vec k) :
    score (penalty J) u = -∑ i ∈ J, u i := by
  simp [score,penalty,ite_mul]

theorem penalty_max (J : Finset (Fin k)) [NeZero n] {u : Vec k} (hu : Body n u) :
    score (penalty J) u ≤ 0 ∧ (score (penalty J) u = 0 ↔ ∀ i ∈ J, u i = 0) := by
  rw [score_penalty,neg_nonpos,neg_eq_zero]
  exact ⟨sum_nonneg (fun i _ => body_nonneg hu i),
    sum_eq_zero_iff_of_nonneg (fun i _ => body_nonneg hu i)⟩


theorem root_zero (n k : ℕ) : rootPoly n (0 : Vec k) = X ^ n := by
  induction k with
  | zero => rw [rootPoly]
  | succ k ih =>
    have e : drop (0 : Vec (k+1)) = 0 := rfl
    simp [rootPoly,e,ih]

theorem top_last_unit (n k : ℕ) [NeZero n] :
    IsGreatest (RootSet n (extend (0 : Vec k) 1)) 1 := by
  have hn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have he : ∀ t : ℝ, (rootPoly n (extend (0 : Vec k) 1)).eval t =
      t^(n-1) * (t-1) := by
    intro t
    rw [eval_extend,root_zero,derivative_X_pow,eval_mul,eval_C,eval_pow,eval_pow,eval_X,
      ← mul_assoc,one_div,inv_mul_cancel₀ hn,one_mul]
    have hp : t ^ n = t ^ (n-1) * t := by
      rw [← pow_succ,Nat.sub_add_cancel (NeZero.pos n)]
    rw [hp,mul_sub,mul_one]
  refine ⟨by show (rootPoly n _).eval 1 = 0; simp [he],?_⟩
  intro t ht
  by_contra! h
  have h' := show (rootPoly n _).eval t = 0 from ht
  rw [he] at h'
  exact (mul_pos (pow_pos (zero_lt_one.trans h) _) (sub_pos.mpr h)).ne' h'

theorem last_bound [NeZero n] {u : Vec (k+1)} (h : Body n u) : u (Fin.last k) ≤ 1 := by
  have hh := h _ _ (top_last_unit n k)
  rw [score_step,drop_extend,extend_last,one_mul] at hh
  simpa [score] using hh

theorem body_le_one [NeZero n] {u : Vec k} (h : Body n u) (i : Fin k) : u i ≤ 1 := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    simpa using last_bound (body_pull h (Equiv.swap (Fin.last k) i))

end Lift96
