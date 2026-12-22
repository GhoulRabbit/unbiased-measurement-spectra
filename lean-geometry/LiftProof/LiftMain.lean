import LiftProof.Exact
import LiftProof.Form
/-! Projection of one affine positive semidefinite system in k + 2(k-1)(n-1) blocks. -/
noncomputable section
namespace Lift96
open Matrix Finset
variable {n k : ℕ}

abbrev Edge (k n : ℕ) := Fin (k-1) × Fin (n-1)
abbrev Block (k n : ℕ) := Fin k ⊕ (Edge k n × Bool)

def leftIx (i : Fin (k-1)) : Fin k := ⟨i.val,by omega⟩
def rightIx (i : Fin (k-1)) : Fin k := ⟨i.val+1,by omega⟩

def pencil (M : Fin k → Mat n) (s : Edge k n → ℝ) (Z : Edge k n → Mat n) :
    Block k n → Mat n
  | .inl i => M i
  | .inr (a,false) => Z a
  | .inr (a,true) => Z a - (M (leftIx a.1) - s a • (1 : Mat n))

def Feasible (u : Vec k) (M : Fin k → Mat n) (s : Edge k n → ℝ)
    (Z : Edge k n → Mat n) : Prop :=
  (∀ i, (M i).trace = 1 ∧ Antitone (M i).diag ∧ hit (M i) = u i) ∧
  (∀ a : Edge k n, ((a.2.val+1:ℕ):ℝ) * s a + (Z a).trace ≤
    initial (M (rightIx a.1)).diag (a.2.val+1)) ∧
  ∀ j : Block k n, (pencil M s Z j).PosSemidef

theorem blocks_iff {u : Vec k} (M : Fin k → Mat n) :
    Represents M u ↔ ∃ s Z, Feasible u M s Z := by
  constructor
  · rintro ⟨b,g⟩
    have e (a : Edge k n) : Test (M (leftIx a.1)) (a.2.val+1)
        (initial (M (rightIx a.1)).diag (a.2.val+1)) :=
      g (leftIx a.1) (by simp only [leftIx]; omega) _ (by omega) (by omega)
    unfold Test at e
    choose s Z h1 h2 h3 using e
    refine ⟨s,Z,fun i => ⟨(b i).1.2,(b i).2⟩,h3,?_⟩
    rintro (i|⟨a,_|_⟩)
    · exact (b i).1.1
    · exact h1 a
    · exact h2 a
  · rintro ⟨s,Z,b,h,hp⟩
    refine ⟨fun i => ⟨⟨hp (.inl i),(b i).1⟩,(b i).2⟩,?_⟩
    intro i hi t ht ht'
    let j : Fin (k-1) := ⟨i.val,by omega⟩
    let a : Edge k n := (j,⟨t-1,by omega⟩)
    have eq : a.2.val+1 = t := Nat.sub_add_cancel ht
    have hh := h a
    rw [eq] at hh
    exact ⟨s a,Z a,hp (.inr (a,false)),hp (.inr (a,true)),hh⟩

theorem block_count (k n : ℕ) :
    Fintype.card (Block k n) = k + 2*(k-1)*(n-1) := by
  simp only [Block,Edge,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  ring

/-- Signed support and the full lifted membership test. No underlying measurement system
    is assumed. Each matrix has real entries and order n. -/
theorem lift_iff [NeZero n] (u : Vec k) : Body n u ↔
    ∃ (M : Fin k → Mat n) (s : Edge k n → ℝ) (Z : Edge k n → Mat n), Feasible u M s Z := by
  rw [body_chain,chain_indexed]
  exact exists_congr fun M => realizes_sdp.trans (blocks_iff M)

theorem support_sdp [NeZero n] (w : Vec k) :
    ∃ (u : Vec k) (M : Fin k → Mat n) (s : Edge k n → ℝ) (Z : Edge k n → Mat n),
      Feasible u M s Z ∧ IsGreatest (RootSet n w) (score w u) ∧
      ∀ v : Vec k, Body n v → score w v ≤ score w u := by
  obtain ⟨u,h,hr,_⟩ := root_support (n:=n) w
  obtain ⟨M,s,Z,hz⟩ := (lift_iff _).mp (rec_test h)
  exact ⟨u,M,s,Z,hz,hr,fun _ hv => hv w _ hr⟩

end Lift96
