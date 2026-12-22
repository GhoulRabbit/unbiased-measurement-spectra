import LiftProof.Suppression

/-! Iteration of the reduction and the exceptional one-dimensional case. -/
noncomputable section
namespace Lift96
open Polynomial Finset
variable {n m k : ℕ}

def pad : (m : ℕ) → Vec k → Vec (k+m)
  | 0, u => u
  | m+1, u => extend (pad m u) 0

@[simp] theorem pad_left (u : Vec k) (m : ℕ) (i : Fin k) :
    pad m u (i.castAdd m) = u i := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have he : i.castAdd (m+1) = (i.castAdd m).castSucc := rfl
    rw [pad,he]
    exact congrFun (drop_extend _ _) (i.castAdd m) |>.trans ih

@[simp] theorem pad_right (u : Vec k) (m : ℕ) (i : Fin m) :
    pad m u (i.natAdd k) = 0 := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have he : (Fin.last m).natAdd k = Fin.last (k+m) := rfl
      rw [pad,he]
      exact extend_last (pad m u) 0
    · have he : j.castSucc.natAdd k = (j.natAdd k).castSucc := rfl
      rw [pad,he]
      exact (congrFun (drop_extend _ _) (j.natAdd k)).trans (ih j)

theorem pad_smul (u : Vec k) (m : ℕ) (c : ℝ) :
    pad m (c • u) = c • pad m u := by
  funext i
  induction m with
  | zero => rfl
  | succ m ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [pad,pad,Pi.smul_apply,extend_last,extend_last,smul_zero]
    · simp only [pad,extend,Fin.snoc_castSucc,Pi.smul_apply]
      exact ih j

def shrink (n m : ℕ) : ℝ := (n:ℝ) / ↑(n+m)

theorem shrink_pos (n m : ℕ) [NeZero n] : 0 < shrink n m := by
  have h := NeZero.pos n
  exact div_pos (Nat.cast_pos.mpr h) (Nat.cast_pos.mpr (by omega))

theorem shrink_step (n m : ℕ) [NeZero n] :
    shrink n (m+1) = ratio (n+m) * shrink n m := by
  have hn : (↑(n+m) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := NeZero.pos n; omega)
  unfold shrink ratio
  rw [← Nat.add_assoc,Nat.cast_succ]
  rw [Nat.cast_add] at hn
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [Nat.cast_add]
  field_simp
  ring

theorem suppress_many (n m : ℕ) [NeZero n] (u : Vec k) :
    Body (n+m) (pad m (shrink n m • u)) ↔ Body n u := by
  induction m with
  | zero =>
    have e : shrink n 0 = 1 := div_self (Nat.cast_ne_zero.mpr (NeZero.ne _))
    rw [e,one_smul]
    rfl
  | succ m ih =>
    haveI : NeZero (n+m) := ⟨by have := NeZero.pos n; omega⟩
    rw [pad,shrink_step,mul_smul,pad_smul _ _ (ratio _)]
    exact (suppression (n+m) _).trans ih

theorem section_tail (n m : ℕ) [NeZero n] (u : Vec k) :
    Body (n+m) (pad m u) ↔ ∃ v : Vec k, Body n v ∧ u = shrink n m • v := by
  constructor
  · intro h
    have e := smul_inv_smul₀ (shrink_pos n m).ne' u
    exact ⟨(shrink n m)⁻¹ • u,(suppress_many n m _).mp (by rwa [e]),e.symm⟩
  · rintro ⟨v,h,rfl⟩
    exact (suppress_many n m _).mpr h

theorem poly_one (w : Vec k) : rootPoly 1 w = X - C (∑ i, w i) := by
  induction k with
  | zero => simp [rootPoly]
  | succ k ih =>
    rw [rootPoly,ih,derivative_sub,derivative_X,derivative_C,sub_zero,mul_one,
      Nat.cast_one,div_one,Fin.sum_univ_castSucc,map_add,← sub_sub]
    rfl

theorem body_one (u : Vec k) : Body 1 u ↔ ∀ i, u i = 1 := by
  have top (w : Vec k) : IsGreatest (RootSet 1 w) (∑ i, w i) := by
    simp only [RootSet,poly_one,eval_sub,eval_X,eval_C,sub_eq_zero]
    exact ⟨rfl,fun _ h => le_of_eq h⟩
  constructor
  · intro h i
    have aux (a : ℝ) : a * u i ≤ a := by
      let w : Vec k := fun j => if j=i then a else 0
      simpa [w,score] using h w _ (top w)
    have hp := aux 1
    have hm := aux (-1)
    linarith
  · intro h w a ha
    rw [← (top w).unique ha]
    simp [score,h]

theorem empty_tail (n m : ℕ) (hn : 0 < n) (hm : n ≤ m) (u : Vec k) :
    ¬ Body n (pad m u) := by
  induction n generalizing m u with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      intro h
      rw [pad] at h
      by_cases hz : n = 0
      · subst n
        have hh := (body_one _).mp h (Fin.last (k+m))
        exact zero_ne_one ((extend_last (pad m u) 0).symm.trans hh)
      · haveI : NeZero n := ⟨hz⟩
        obtain ⟨v,hv,he⟩ := (one_section n _).mp h
        have eq : pad m ((ratio n)⁻¹ • u) = v := by
          rw [pad_smul,he,inv_smul_smul₀ (ratio_pos n).ne']
        exact ih m (by omega) (by omega : n ≤ m) ((ratio n)⁻¹ • u) (eq.symm ▸ hv)

end Lift96
