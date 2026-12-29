import LiftProof.WeightedRoot
/-! Deleting a final coordinate at a multiple root. The same reduction applies
    to a possibly simple root supported by a point with a zero coordinate. -/
noncomputable section
namespace Lift96
open Polynomial Finset
variable {n k : ℕ} {w u : Vec k} {a s : ℝ}

theorem increasing_strict {Q : ℝ[X]} {a : ℝ}
    (h : ∀ t, a < t → 0 < (derivative Q).eval t) :
    StrictMonoOn (fun t => Q.eval t) (Set.Ici a) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici a)
    (f' := fun t => (derivative Q).eval t)
  · exact fun t _ => (Q.hasDerivAt t).continuousAt.continuousWithinAt
  · exact fun t _ => (Q.hasDerivAt t).hasDerivWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    exact h _ ht

theorem drop_stationary (hn : 2 ≤ n) (ha : IsGreatest (RootSet n (extend w s)) a)
    (hd : (shiftPoly n w).eval a = 0) :
    IsGreatest (RootSet n w) a ∧ (derivative (rootPoly n w)).eval a = 0 ∧ s ≤ 0 := by
  cases n with
  | zero => omega
  | succ n =>
    have : NeZero n := ⟨by omega⟩
    have hh : (derivative (rootPoly (n+1) w)).eval a = 0 := by
      rw [shiftPoly,eval_mul,eval_C] at hd
      exact (mul_eq_zero.mp hd).resolve_left (by positivity)
    have he : (rootPoly (n+1) w).eval a = 0 := by
      have h0 := show (rootPoly (n+1) (extend w s)).eval a = 0 from ha.1
      rwa [eval_extend,hh,mul_zero,sub_zero] at h0
    obtain ⟨y,hy,_⟩ := exact_support (n:=n) (ratio n • w)
    have hl := critical_lower hy ha
    have hQ : IsGreatest (RootSet (n+1) w) a := by
      refine ⟨he,?_⟩
      intro t ht
      by_contra! h
      have hi := increasing_strict (Q:=rootPoly (n+1) w) (a:=a)
        (fun _ h' => critical_pos hy (hl.trans_lt h'))
      exact (hi (Set.mem_Ici.mpr le_rfl) h.le h).ne
        (he.trans (show (rootPoly (n+1) w).eval t = 0 from ht).symm)
    obtain ⟨b,hb,hbound⟩ := top_above_prefix _ _ _ ha
    rw [hb.unique hQ] at hbound
    refine ⟨hQ,hh,?_⟩
    by_contra! h
    exact (not_le_of_gt (lt_add_of_pos_right _ (mul_pos h (by positivity)))) hbound

theorem multiple_nonpos (hn : 2 ≤ n) (ha : IsGreatest (RootSet n w) a)
    (hd : (derivative (rootPoly n w)).eval a = 0) :
    a = 0 ∧ ∀ i, w i ≤ 0 := by
  have : NeZero n := ⟨by omega⟩
  induction k with
  | zero =>
    have he : (rootPoly n w).eval a = 0 := ha.1
    rw [rootPoly,eval_pow,eval_X] at he
    exact ⟨by_contra fun h => (pow_ne_zero _ h) he,fun i => Fin.elim0 i⟩
  | succ k ih =>
    let s := w (Fin.last k)
    have hx : extend (drop w) s = w := extend_drop _
    have he : IsGreatest (RootSet n (extend (drop w) s)) a := by rwa [hx]
    obtain ⟨v,hv,ht,_⟩ := root_support (n:=n) (extend (drop w) s)
    have h := winner_slope (show v ∈ Winners n (extend (drop w) s) from ⟨rec_test hv,ht⟩) he
    rw [hx,hd,mul_zero] at h
    obtain ⟨hQ,hD,hs⟩ := drop_stationary hn he h.symm
    obtain ⟨hzero,hprev⟩ := ih hQ hD
    exact ⟨hzero,fun i => Fin.lastCases hs (fun j => hprev j) i⟩

theorem touches_zero (hn : 2 ≤ n) (hu : u ∈ Winners n w) (i : Fin k) (hi : u i = 0) :
    score w u = 0 ∧ ∀ j, w j ≤ 0 := by
  have : NeZero n := ⟨by omega⟩
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    let e := Equiv.swap (Fin.last k) i
    let z := w ∘ e
    let s := z (Fin.last k)
    have hz : extend (drop z) s = w ∘ e := extend_drop _
    have hh : u ∘ e ∈ Winners n (extend (drop z) s) := by
      rw [hz]
      exact Winners.pull hu e
    have he : IsGreatest (RootSet n (extend (drop z) s)) (score w u) := by
      have hx := hh.2
      rwa [hz,score_reindex,← hz] at hx
    have h := winner_slope hh he
    have h0 : (u ∘ e) (Fin.last k) = 0 := by simp [e,hi]
    rw [h0,zero_mul] at h
    obtain ⟨hQ,hD,hs⟩ := drop_stationary hn he h.symm
    obtain ⟨hzero,hprev⟩ := multiple_nonpos hn hQ hD
    refine ⟨hzero,?_⟩
    intro j
    obtain ⟨l,rfl⟩ := e.surjective j
    change z l ≤ 0
    exact Fin.lastCases hs (fun b => hprev b) l

end Lift96
