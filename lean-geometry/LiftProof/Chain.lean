import LiftProof.Stage
/-! Iterate the ordered optimizers, starting at the last setting. -/
noncomputable section
open Matrix Finset
namespace Lift96
variable {n k : ℕ}

def drop (u : Vec (k+1)) : Vec k := fun i => u i.castSucc

def score (w u : Vec k) : ℝ := ∑ i, w i * u i

theorem score_step (w u : Vec (k+1)) :
    score w u = score (drop w) (drop u) + w (Fin.last k) * u (Fin.last k) :=
  Fin.sum_univ_castSucc _

theorem snoc_data (v : Vec k) (z : ℝ) :
    ∃ u : Vec (k+1), drop u = v ∧ u (Fin.last k) = z := by
  refine ⟨Fin.snoc v z,?_,?_⟩
  · funext i
    simp [drop]
  · simp

def Rec (b : Vec n) : {k : ℕ} → Vec k → Vec n → Prop
  | 0, _, a => a = b
  | k+1, w, a => ∃ c U, Rec b (drop w) c ∧ resolution (Stage c (w (Fin.last k))) a U

def Chain : {k : ℕ} → Vec n → Vec k → Prop
  | 0, _, _ => True
  | k+1, d, u => ∃ X, Permitted X d ∧ hit X = u (Fin.last k) ∧ Chain X.diag (drop u)

theorem has_rec (b : Vec n) (w : Vec k) : ∃ a, Rec b w a := by
  induction k with
  | zero => exact ⟨b,rfl⟩
  | succ k ih =>
    obtain ⟨c,hc⟩ := ih (drop w)
    obtain ⟨a,U,ha⟩ := exists_res (stage_herm c (w (Fin.last k)))
    exact ⟨a,c,U,hc,ha⟩

theorem Rec.sorted {b a : Vec n} {w : Vec k} (r : Rec b w a) (hb : Antitone b) :
    Antitone a := by
  cases k with
  | zero => have e : a = b := r; exact e.symm ▸ hb
  | succ k =>
    obtain ⟨_,_,_,h⟩ := r
    exact h.1

theorem chain_bound {d a : Vec n} {w u : Vec k} (r : Rec 0 w a)
    (h : Chain d u) : score w u ≤ score a d := by
  induction k generalizing a d with
  | zero =>
    have e : a = 0 := r
    simp [score,e]
  | succ k ih =>
    obtain ⟨c,U,hc,hr⟩ := r
    obtain ⟨X,hx,he,hprev⟩ := h
    rw [score_step,← he]
    have e := permitted_le hr hx
    rw [hits_trace] at e
    exact le_trans (add_le_add (ih hc hprev) le_rfl) e

theorem chain_attains {d a : Vec n} {w : Vec k} (r : Rec 0 w a)
    (hd : Prob d) : ∃ u, Chain d u ∧ score w u = score a d := by
  induction k generalizing a d with
  | zero =>
    have e : a = 0 := r
    exact ⟨0,trivial,by simp [score,e]⟩
  | succ k ih =>
    obtain ⟨c,U,hc,hr⟩ := r
    have hs : Antitone c := hc.sorted (fun _ _ _ => le_rfl)
    obtain ⟨X,hx,he⟩ := stage_opt hs hd hr
    obtain ⟨v,hv,hval⟩ := ih hc hx.prob
    obtain ⟨u,hu,hlast⟩ := snoc_data v (hit X)
    refine ⟨u,⟨X,hx,hlast.symm,by rw [hu]; exact hv⟩,?_⟩
    rw [score_step,hlast,hu,hval]
    rw [hits_trace] at he
    exact he

end Lift96
