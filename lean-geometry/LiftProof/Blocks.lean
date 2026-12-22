import LiftProof.Diagonal
/-! A prefix of eigenvalues, tested by two positive semidefinite blocks. -/
noncomputable section
open Matrix Finset
namespace Lift96
variable {n : ℕ} {A U : Mat n} {x : Vec n}

def Test (A : Mat n) (t : ℕ) (a : ℝ) : Prop :=
  ∃ (s : ℝ) (Z : Mat n), Z.PosSemidef ∧ (Z - (A - s • (1 : Mat n))).PosSemidef ∧
    (t : ℝ) * s + Z.trace ≤ a

theorem initial_const {t : ℕ} (ht : t ≤ n) (s : ℝ) :
    initial (fun _ : Fin n => s) t = t * s := by
  induction n with
  | zero =>
    have e : t = 0 := Nat.eq_zero_of_le_zero ht
    simp [initial,e]
  | succ m ih =>
    rcases lt_or_eq_of_le ht with h | h
    · rw [initial_step _ (Nat.le_of_lt_succ h)]
      exact ih (Nat.le_of_lt_succ h)
    · subst t
      rw [initial_all _ le_rfl]
      simp

theorem diag_sub (x y : Vec n) :
    diagonal (fun i => x i-y i) = diagonal x - diagonal y := by
  ext i j
  by_cases e : i=j <;> simp [diagonal_apply,e]

theorem diag_const (s : ℝ) :
    diagonal (fun _ : Fin n => s) = s • (1 : Mat n) := by
  ext i j
  by_cases e : i=j <;> simp [diagonal_apply,one_apply,e]

theorem resolution.shift (ha : resolution A x U) (s : ℝ) :
    A - s • (1 : Mat n) = U * diagonal (fun i => x i - s) * Uᵀ := by
  rw [diag_sub,diag_const,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,
    Matrix.mul_one,Matrix.smul_mul,ha.2.1.2,← ha.2.2]

theorem le_of_test {t : ℕ} (ht : t ≤ n) (ha : resolution A x U) {c : ℝ}
    (hc : Test A t c) : initial x t ≤ c := by
  obtain ⟨s,Z,hz,he,hle⟩ := hc
  have h0 := compress hz U
  have h1 := compress he U
  rw [ha.shift, Matrix.mul_sub, Matrix.sub_mul, ha.2.1.sand_diag] at h1
  apply le_trans _ hle
  rw [← initial_const ht, ← ha.2.1.trace Z]
  unfold initial
  simp only [Matrix.trace,diag_apply,← sum_add_distrib]
  refine sum_le_sum ?_
  intro i _
  by_cases hi : i.val < t
  · have v := dpos h1 i
    simp only [Matrix.sub_apply,diagonal_apply_eq] at v
    rw [if_pos hi,if_pos hi]
    linarith
  · rw [if_neg hi,if_neg hi,zero_add]
    exact dpos h0 i

theorem test_of_le {t : ℕ} (ht : t < n) (ha : resolution A x U) {c : ℝ}
    (hc : initial x t ≤ c) : Test A t c := by
  let s := x ⟨t,ht⟩
  let z : Vec n := fun i => max (x i - s) 0
  have hz : (diagonal z).PosSemidef :=
    posSemidef_diagonal_iff.mpr fun i => le_max_right _ _
  refine ⟨s,U * diagonal z * Uᵀ,sandwich hz U,?_,?_⟩
  · rw [ha.shift,← Matrix.sub_mul,← Matrix.mul_sub, ← diag_sub]
    exact sandwich (posSemidef_diagonal_iff.mpr fun i =>
      sub_nonneg.mpr (le_max_left _ _)) U
  · rw [trace_mul_cycle,ha.2.1.1,one_mul,trace_diagonal,← initial_const ht.le]
    apply le_trans _ hc
    unfold initial
    rw [← sum_add_distrib]
    refine sum_le_sum ?_
    intro i _
    by_cases hi : i.val < t
    · have hi' : s ≤ x i := ha.1 (Fin.le_def.mpr hi.le)
      simp only [z,if_pos hi,max_eq_left (sub_nonneg.mpr hi')]
      linarith
    · have hi' : x i ≤ s := ha.1 (Fin.le_def.mpr (le_of_not_gt hi))
      simp only [z,if_neg hi,max_eq_right (sub_nonpos.mpr hi'),add_zero,le_refl]

theorem test_iff {t : ℕ} (ht : t < n) (ha : resolution A x U) {a : ℝ} :
    Test A t a ↔ initial x t ≤ a := ⟨le_of_test ht.le ha,test_of_le ht ha⟩

theorem dom_test_iff (ha : resolution A x U) (d : Vec n) :
    Dominated x d ↔ A.trace = ∑ i,d i ∧
      ∀ t, 0 < t → t < n → Test A t (initial d t) := by
  rw [trace_res ha]
  refine ⟨fun h => ⟨h.1,fun t _ ht => test_of_le ht ha (h.2 t)⟩,?_⟩
  rintro ⟨h,m⟩
  refine ⟨h,?_⟩
  intro t
  by_cases ht : t < n
  · by_cases he : t = 0
    · simp [he,initial]
    exact le_of_test ht.le ha (m t (Nat.pos_of_ne_zero he) ht)
  rw [initial_all _ (le_of_not_gt ht), initial_all _ (le_of_not_gt ht),h]

end Lift96
