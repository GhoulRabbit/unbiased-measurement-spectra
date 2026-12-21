import Unbiased.FilterPoly

/-! Individual columns of a unitary eigenbasis, represented by square
matrices so that all polynomial identities are ordinary products. -/
noncomputable section
namespace Unbiased
open Finset
variable {D : Type*} [Fintype D] [DecidableEq D]

def col (U : Mat D) (j : D) : Mat D := Matrix.of fun r c => if c = j then U r c else 0

theorem col_sum (U : Mat D) : ∑ j, col U j = U := by
  apply Matrix.ext
  intro r c
  simp [Matrix.sum_apply,col]

omit [Fintype D] in
theorem col_apply (U : Mat D) (j r c : D) : col U j r c = if c = j then U r c else 0 := rfl

theorem mul_col (A U : Mat D) (j : D) : A * col U j = col (A*U) j := by
  apply Matrix.ext
  intro r c
  by_cases e0 : c = j <;> simp [Matrix.mul_apply,col_apply,e0]

theorem col_nonzero {U V : Mat D} (hu : V*U=1) (j : D) : col U j ≠ 0 := by
  intro hz
  have he := mul_col V U j
  rw [hu,hz,mul_zero] at he
  have z := congrArg (fun A : Mat D => A j j) he
  simp [col_apply] at z

variable {A : Mat D}

theorem eig_intertwine (h : A.IsHermitian) :
    A * (h.eigenvectorUnitary : Mat D) =
      (h.eigenvectorUnitary : Mat D) * asDiag h.eigenvalues := by
  let U : Mat D := h.eigenvectorUnitary
  have iv : star U * U = 1 := unitary.coe_star_mul_self _
  calc
    _ = U * asDiag h.eigenvalues * star U * U :=
      congrArg (· * U) h.spectral_theorem
    _ = _ := by rw [mul_assoc,iv,mul_one]

theorem eigen_col (h : A.IsHermitian) (j : D) :
    A * col h.eigenvectorUnitary j = h.eigenvalues j • col h.eigenvectorUnitary j := by
  rw [mul_col,eig_intertwine h]
  apply Matrix.ext
  intro r c
  by_cases hc : c = j <;>
    simp [col_apply,hc,Matrix.smul_apply,Complex.real_smul,asDiag,Matrix.mul_diagonal,mul_comm]

theorem by_columns {R S : Mat D} (h : A.IsHermitian)
    (he : ∀ j, R * col h.eigenvectorUnitary j = S * col h.eigenvectorUnitary j) :
    R = S := by
  have eq := sum_congr (s₁ := univ) rfl (fun j _ => he j)
  rw [← mul_sum,← mul_sum,col_sum] at eq
  let U : Mat D := h.eigenvectorUnitary
  have ri : U * star U = 1 := unitary.coe_mul_star_self _
  have e2 := congrArg (· * star U) eq
  change R * U * star U = S * U * star U at e2
  rwa [mul_assoc,mul_assoc,ri,mul_one,mul_one] at e2

end Unbiased
