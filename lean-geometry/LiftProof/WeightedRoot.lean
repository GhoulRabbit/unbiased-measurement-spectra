import LiftProof.Slope
/-! Every maximizing vector satisfies the same equation, even at a multiple root. -/
noncomputable section
namespace Lift96
open Polynomial Finset
variable {n k : ℕ} {w u v : Vec k} {a : ℝ}

def Winners (n : ℕ) (w : Vec k) : Set (Vec k) :=
  {u | Body n u ∧ IsGreatest (RootSet n w) (score w u)}

theorem Winners.bound {v : Vec k} (hu : u ∈ Winners n w) (hv : Body n v) :
    score w v ≤ score w u := hv _ _ hu.2

theorem Winners.pull (hu : u ∈ Winners n w) (e : Equiv.Perm (Fin k)) :
    u ∘ e ∈ Winners n (w ∘ e) := by
  refine ⟨body_pull hu.1 _,?_⟩
  unfold RootSet
  rw [poly_reindex,score_reindex]
  exact hu.2

theorem score_incr (w : Vec k) (s t : ℝ) (u : Vec (k+1)) :
    score (extend w (s+t)) u = score (extend w s) u + t * u (Fin.last k) := by
  rw [score_step,score_step,drop_extend,drop_extend,extend_last,extend_last,add_mul,add_assoc]

def shiftPoly (n : ℕ) (w : Vec k) : ℝ[X] := C (n:ℝ)⁻¹ * derivative (rootPoly n w)

theorem eval_incr (n : ℕ) (w : Vec k) (s t x : ℝ) :
    (rootPoly n (extend w (s+t))).eval x =
    (rootPoly n (extend w s)).eval x - t * (shiftPoly n w).eval x := by
  rw [eval_extend,eval_extend,shiftPoly,eval_mul,eval_C]
  simp only [div_eq_mul_inv]
  ring

theorem winner_slope [NeZero n] {s : ℝ} {p : Vec (k+1)} (hp : p ∈ Winners n (extend w s))
    (ha : IsGreatest (RootSet n (extend w s)) a) :
    p (Fin.last k) * (derivative (rootPoly n (extend w s))).eval a = (shiftPoly n w).eval a := by
  have hb := hp.1
  have he : score (extend w s) p = a := hp.2.unique ha
  apply slope_bounds ha.1 (fun _ h => positive_above ha h) (body_nonneg hb _)
  · intro t ht
    obtain ⟨v,hv,hx,_⟩ := root_support (n:=n) (extend w (s+t))
    refine ⟨score (extend w (s+t)) v,?_,?_,?_⟩
    · have h := hb _ _ hx
      rw [score_incr,he] at h
      exact h
    · have h := (rec_test hv) _ _ ha
      rw [score_incr w s t v]
      exact add_le_add h ((mul_le_mul_of_nonneg_left (last_bound (rec_test hv)) ht.le).trans_eq
        (mul_one _))
    · exact sub_eq_zero.mp ((eval_incr _ _ _ _ _).symm.trans (show (rootPoly n _).eval _ = 0 from hx.1))
  · intro t ht
    obtain ⟨v,hv,hx,_⟩ := root_support (n:=n) (extend w (s + -t))
    refine ⟨score (extend w (s + -t)) v,?_,?_,?_⟩
    · have h := hb _ _ hx
      rw [score_incr,he,neg_mul,← sub_eq_add_neg] at h
      exact h
    · have h := (rec_test hv) _ _ ha
      rw [score_incr w s (-t) v,neg_mul,← sub_eq_add_neg]
      exact (sub_le_self _ (mul_nonneg ht.le (body_nonneg (rec_test hv) _))).trans h
    · have he' := sub_eq_zero.mp ((eval_incr _ _ _ _ _).symm.trans (show (rootPoly n _).eval _ = 0 from hx.1))
      rwa [neg_mul] at he'

theorem simple_single [NeZero n] (ha : IsGreatest (RootSet n w) a)
    (hd : (derivative (rootPoly n w)).eval a ≠ 0) :
    (Winners n w).Subsingleton := by
  intro p hp q hq
  funext i
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    let e := Equiv.swap (Fin.last k) i
    let x := w ∘ e
    have hx : extend (drop x) (x (Fin.last k)) = w ∘ e := extend_drop _
    have hr : rootPoly n (extend (drop x) (x (Fin.last k))) = rootPoly n w := by
      rw [hx,poly_reindex]
    have hh : IsGreatest (RootSet n (extend (drop x) (x (Fin.last k)))) a := by
      unfold RootSet
      rw [hr]
      exact ha
    have htop (u : Vec (k+1)) (hu : u ∈ Winners n w) :=
      winner_slope (show u ∘ e ∈ Winners n (extend (drop x) (x (Fin.last k))) by
        rw [hx]; exact Winners.pull hu e) hh
    have eq := (htop p hp).trans (htop q hq).symm
    rw [hr] at eq
    simpa [e] using mul_right_cancel₀ hd eq

end Lift96
