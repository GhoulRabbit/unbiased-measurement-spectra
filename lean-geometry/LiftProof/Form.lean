import LiftProof.Roots
/-! A chain in k indexed matrices, with precisely k-1 links. -/
noncomputable section
namespace Lift96
open Matrix Finset
variable {n k : ℕ}

def after (M : Fin k → Mat n) (d : Vec n) (i : Fin k) : Vec n :=
  if h : i.val+1 < k then (M ⟨i.val+1,h⟩).diag else d

def Realizes (M : Fin k → Mat n) (d : Vec n) (u : Vec k) : Prop :=
  ∀ i, Permitted (M i) (after M d i) ∧ hit (M i) = u i

theorem after_step (M : Fin (k+1) → Mat n) (d : Vec n) (i : Fin k) :
    after M d i.castSucc =
      after (fun j : Fin k => M j.castSucc) (M (Fin.last k)).diag i := by
  rw [after,after]
  simp only [Fin.val_castSucc]
  rw [dite_eq_left (show i.val+1 < k+1 by omega)]
  by_cases h : i.val+1 < k
  · rw [dite_eq_left h]; rfl
  · rw [dite_eq_right h]
    have e : (⟨i.val+1,by omega⟩ : Fin (k+1)) = Fin.last k := by
      apply Fin.ext
      simp only [Fin.val_last]
      omega
    rw [e]

theorem after_last (M : Fin (k+1) → Mat n) (d : Vec n) :
    after M d (Fin.last k) = d := by simp [after]

theorem realizes_step (M : Fin (k+1) → Mat n) (d : Vec n) (u : Vec (k+1)) :
    Realizes M d u ↔
      (Permitted (M (Fin.last k)) d ∧ hit (M (Fin.last k)) = u (Fin.last k)) ∧
      Realizes (fun i : Fin k => M i.castSucc) (M (Fin.last k)).diag (drop u) := by
  constructor
  · intro h
    refine ⟨by simpa only [after_last] using h (Fin.last k),fun i => ?_⟩
    simpa only [after_step,drop] using h i.castSucc
  rintro ⟨e,g⟩ i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [after_last]; exact e
  · rw [after_step]; exact g j

theorem chain_indexed {d : Vec n} {u : Vec k} :
    Chain d u ↔ ∃ M, Realizes M d u := by
  induction k generalizing d with
  | zero =>
    exact ⟨fun _ => ⟨0,fun i => Fin.elim0 i⟩,fun _ => trivial⟩
  | succ k ih =>
    constructor
    · rintro ⟨X,hx,he,h⟩
      obtain ⟨M,hm⟩ := ih.mp h
      let R : Fin (k+1) → Mat n := Fin.snoc M X
      refine ⟨R,(realizes_step _ _ _).mpr ?_⟩
      have h1 : R (Fin.last k) = X := by simp [R]
      have h2 : (fun i : Fin k => R i.castSucc) = M := by ext; simp [R]
      rw [h1,h2]
      exact ⟨⟨hx,he⟩,hm⟩
    · rintro ⟨M,hM⟩
      obtain ⟨⟨hx,hz⟩,hprev⟩ := (realizes_step _ _ _).mp hM
      exact ⟨_,hx,hz,ih.mpr ⟨_,hprev⟩⟩

theorem dom_apex [NeZero n] {x : Vec n} (h : Prob x) : Dominated x (apex n) := by
  refine ⟨h.2.2.trans (apex_prob n).2.2.symm,?_⟩
  intro t
  by_cases he : t=0
  · simp [he,initial]
  have ha : initial (apex n) t = 1 := by
    rw [initial,sum_eq_single 0]
    · simp [apex,Nat.pos_of_ne_zero he]
    · intro j _ hj
      simp [apex,hj]
    · simp
  rw [ha,← h.2.2]
  refine sum_le_sum ?_
  intro i _
  split
  · exact le_rfl
  · exact h.2.1 i

theorem permitted_apex [NeZero n] {X : Mat n} (hx : Density X) (hs : Antitone X.diag) :
    Permitted X (apex n) := by
  obtain ⟨x,V,hr⟩ := exists_res hx.1.1
  exact ⟨hx,hs,x,V,hr,dom_apex ⟨hr.1,hr.nonneg hx.1,(trace_res hr).symm.trans hx.2⟩⟩

def Represents (M : Fin k → Mat n) (u : Vec k) : Prop :=
  (∀ i, Density (M i) ∧ Antitone (M i).diag ∧ hit (M i) = u i) ∧
  ∀ i : Fin k, ∀ h : i.val+1 < k, ∀ t, 0 < t → t < n →
    Test (M i) t (initial (M ⟨i.val+1,h⟩).diag t)

theorem realizes_sdp [NeZero n] {M : Fin k → Mat n} {u : Vec k} :
    Realizes M (apex n) u ↔ Represents M u := by
  constructor
  · intro h
    refine ⟨fun i => ⟨(h i).1.1,(h i).1.2.1,(h i).2⟩,?_⟩
    intro i hi
    have h' := (h i).1
    rw [after,dite_eq_left hi] at h'
    exact ((permitted_sdp (h ⟨i.val+1,hi⟩).1.prob).mp h').2.2
  rintro ⟨p,q⟩ i
  refine ⟨?_,(p i).2.2⟩
  rw [after]
  split
  · next hi =>
      let j : Fin k := ⟨i.val+1,hi⟩
      have hd : Prob (M j).diag :=
        ⟨(p j).2.1,fun l => dpos (A:=M j) (p j).1.1 l,(p j).1.2⟩
      exact (permitted_sdp hd).mpr ⟨(p i).1,(p i).2.1,q i hi⟩
  · exact permitted_apex (p i).1 (p i).2.1

end Lift96
