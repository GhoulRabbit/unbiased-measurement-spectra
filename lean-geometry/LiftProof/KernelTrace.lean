import LiftProof.Maxima
import LiftProof.Domination
/-! A linear supporting functional from the nullspace of a positive semidefinite matrix. -/
noncomputable section
namespace Lift96
open Finset Matrix
variable {d : ℕ} {A B U : Mat d} {x : Vec d}

def nullSum (x : Vec d) (U : Mat d) : Mat d →ₗ[ℝ] ℝ where
  toFun T := ∑ i ∈ zeros x, (Uᵀ * T * U) i i
  map_add' X Y := by
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.add_apply,sum_add_distrib]
  map_smul' a X := by
    simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,RingHom.id_apply,
      smul_eq_mul,mul_sum]

theorem nullSum_self (hr : resolution A x U) : nullSum x U A = 0 := by
  change ∑ i ∈ zeros x, (Uᵀ * A * U) i i = 0
  rw [hr.extract]
  exact sum_eq_zero fun i hi => (diagonal_apply_eq _ _).trans (mem_zeros.mp hi)

theorem nullSum_nn (x : Vec d) (U : Mat d) (hb : B.PosSemidef) :
    0 ≤ nullSum x U B := by
  change 0 ≤ ∑ i ∈ zeros x, (Uᵀ * B * U) i i
  exact sum_nonneg fun i _ => dpos (compress hb U) i

theorem nullSum_empty (hb : B.PosSemidef) (h : nullSum x U B ≤ 0) :
    ∀ i, x i = 0 → (Uᵀ * B * U) i i = 0 := by
  have e : ∑ i ∈ zeros x, (Uᵀ * B * U) i i = 0 := le_antisymm h (nullSum_nn x U hb)
  exact fun i hi => (sum_eq_zero_iff_of_nonneg (fun j _ => dpos (compress hb U) j)).mp e i
    (mem_zeros.mpr hi)


theorem dominate_kernel (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hr : resolution A x U) (h : nullSum x U B ≤ 0) :
    ∃ r : ℝ, 0 < r ∧ (r • A - B).PosSemidef := by
  obtain ⟨r,hp,hd⟩ := dominate_diagonal (hr.nonneg hA) (compress hB U) (nullSum_empty hB h)
  have ht := sandwich hd U
  have he : U * (Uᵀ * B * U) * Uᵀ = B := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hr.2.1.2,one_mul,
      Matrix.mul_assoc,hr.2.1.2,mul_one]
  rw [Matrix.mul_sub,Matrix.sub_mul,he,Matrix.mul_smul,Matrix.smul_mul,← hr.2.2] at ht
  exact ⟨r,hp,ht⟩

end Lift96
