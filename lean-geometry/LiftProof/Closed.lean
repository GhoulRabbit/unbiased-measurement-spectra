import LiftProof.Compact
/-! The graph of feasible chains is closed, including repeated eigenvalues. -/
noncomputable section
namespace Lift96
open Matrix Finset
variable {n k : ℕ}

theorem closed_every {T : Type*} [TopologicalSpace T] {I : Sort*} {p : T → I → Prop}
    (h : ∀ i, IsClosed {q | p q i}) : IsClosed {q | ∀ i, p q i} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter h

theorem closed_pair {T : Type*} [TopologicalSpace T] {p q : T → Prop}
    (h : IsClosed {v | p v}) (g : IsClosed {v | q v}) :
    IsClosed {v | p v ∧ q v} := h.inter g

theorem cont_initial (n t : ℕ) : Continuous (fun x : Vec n => initial x t) := by
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).if_const _ continuous_const

theorem cont_hit (n : ℕ) : Continuous (hit : Mat n → ℝ) := by
  unfold hit
  have h : Continuous (fun X : Mat n => ∑ i, ∑ j, X j i) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => continuous_id.matrix_elem j i
  exact continuous_const.mul h

theorem closed_permitted (n : ℕ) : IsClosed {q : Mat n × Vec n | Permitted q.1 q.2} := by
  have hi : ∀ (X : Mat n) d, Permitted X d ↔ Density X ∧
      (∀ i j, i ≤ j → X j j ≤ X i i) ∧ X.trace = ∑ i,d i ∧
      ∀ R : Mat n, Orth R → ∀ t, initial (Rᵀ * X * R).diag t ≤ initial d t := by
    intro X d
    rw [Permitted,rotate_test]
    exact ⟨fun h => ⟨h.1,fun _ _ e => h.2.1 e,h.2.2.2⟩,
      fun h => ⟨h.1,fun {_ _} e => h.2.1 _ _ e,h.1.1.1,h.2.2⟩⟩
  simp only [hi]
  refine closed_pair ((compact_dens n).isClosed.preimage continuous_fst) ?_
  refine closed_pair ?_ (closed_pair ?_ ?_)
  · refine closed_every fun i => closed_every fun j => closed_every fun _ => ?_
    exact isClosed_le (continuous_fst.matrix_elem j j) (continuous_fst.matrix_elem i i)
  · exact isClosed_eq continuous_fst.matrix_trace
      (continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_snd)
  · refine closed_every fun R => closed_every fun _ => closed_every fun t => ?_
    apply isClosed_le _ ((cont_initial n t).comp continuous_snd)
    exact (cont_initial n t).comp
      (((continuous_const.matrix_mul continuous_fst).matrix_mul continuous_const).matrix_diag)

theorem closed_chain (n k : ℕ) : IsClosed {z : Vec n × Vec k | Chain z.1 z.2} := by
  induction k with
  | zero =>
    simp only [Chain,Set.ofPred_true]
    exact isClosed_univ
  | succ k ih =>
    let D := {X : Mat n | Density X}
    let : CompactSpace D := isCompact_iff_compactSpace.mp (compact_dens n)
    let W := Vec n × Vec (k+1)
    let S : Set (W × D) := {q | Permitted q.2.val q.1.1 ∧
      hit q.2.val = q.1.2 (Fin.last k) ∧ Chain q.2.val.diag (drop q.1.2)}
    have e : {z : W | Chain z.1 z.2} = Prod.fst '' S := by
      ext z
      constructor
      · intro hz
        change Chain z.1 z.2 at hz
        obtain ⟨X,hx,he,hc⟩ := hz
        exact ⟨(z,⟨X,hx.1⟩),⟨hx,he,hc⟩,rfl⟩
      · rintro ⟨⟨y,X⟩,⟨hx,he,hc⟩,rfl⟩
        exact ⟨X.val,hx,he,hc⟩
    have hm : Continuous (fun z : W × D => z.2.val) := continuous_subtypeVal.comp continuous_snd
    have hu : Continuous (fun z : W × D => z.1.2) := continuous_fst.snd
    have hs : IsClosed S := by
      unfold S
      refine closed_pair ((closed_permitted n).preimage (hm.prodMk continuous_fst.fst)) ?_
      refine closed_pair (isClosed_eq ((cont_hit n).comp hm)
        ((continuous_apply (Fin.last k)).comp hu)) ?_
      exact ih.preimage (hm.matrix_diag.prodMk
        (continuous_pi fun i : Fin k => (continuous_apply i.castSucc).comp hu))
    rw [e]
    exact isClosedMap_fst_of_compactSpace _ hs

end Lift96
