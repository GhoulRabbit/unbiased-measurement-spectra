import LiftProof.ConvexChain
/-! Domination by a diagonal form, including a singular form of arbitrary rank. -/
noncomputable section
namespace Lift96
open Matrix Finset
variable {d : ℕ} {B : Mat d} {x : Vec d}

theorem square_sum (f : Vec d) : (∑ j, f j)^2 ≤ (d:ℝ) * ∑ j, f j ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) f

open scoped MatrixOrder Matrix.Norms.Operator in
theorem quadratic_bound (hB : B.PosSemidef) (v : Vec d) :
    v ⬝ᵥ (B *ᵥ v) ≤ ∑ j, (d:ℝ) * B j j * (v j)^2 := by
  obtain ⟨M,hm⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  have e : B = Mᵀ * M := by
    simpa only [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] using hm
  rw [e,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
  calc
    _ = ∑ i, (∑ j, M i j * v j)^2 := by simp [dotProduct,mulVec,pow_two]
    _ ≤ ∑ i, (d:ℝ) * ∑ j, (M i j * v j)^2 := sum_le_sum fun _ _ => square_sum _
    _ = _ := by
      simp only [Matrix.mul_apply,transpose_apply,mul_sum,sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem dominate_diagonal (hx : ∀ i, 0 ≤ x i) (hB : B.PosSemidef)
    (hz : ∀ i, x i = 0 → B i i = 0) :
    ∃ r : ℝ, 0 < r ∧ (r • diagonal x - B).PosSemidef := by
  let f : Vec d := fun i => (d:ℝ) * B i i / x i
  have hf (i : Fin d) : 0 ≤ f i :=
    div_nonneg (mul_nonneg (by positivity) (dpos hB i)) (hx i)
  let r : ℝ := (∑ i, f i) + 1
  have hr : 0 < r := add_pos_of_nonneg_of_pos (sum_nonneg fun i _ => hf i) one_pos
  have he (i : Fin d) : (d:ℝ) * B i i ≤ r * x i := by
    rcases (hx i).eq_or_lt with h | h
    · rw [← h,hz i h.symm,mul_zero,mul_zero]
    · apply (div_le_iff₀ h).mp
      exact (single_le_sum (f:=f) (fun j _ => hf j) (mem_univ i)).trans
        (le_add_of_nonneg_right zero_le_one)
  refine ⟨r,hr,Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_,fun v => ?_⟩⟩
  · rw [IsHermitian,conjTranspose_sub,conjTranspose_smul,star_trivial,
      hB.1.eq,conjTranspose_eq_transpose_of_trivial,diagonal_transpose]
  · rw [star_trivial,sub_mulVec,dotProduct_sub,sub_nonneg,Matrix.smul_mulVec,
      dotProduct_smul,smul_eq_mul]
    apply (quadratic_bound hB v).trans
    simp only [dotProduct,mulVec_diagonal,mul_sum]
    apply sum_le_sum
    intro i _
    refine (mul_le_mul_of_nonneg_right (he i) (sq_nonneg _)).trans_eq ?_
    ring

end Lift96
