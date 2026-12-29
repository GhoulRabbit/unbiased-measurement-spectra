import Unbiased.Concrete
import Unbiased.RowDet
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Matrix.Spectrum

/-! Relate ordinary trace powers to an explicit root list with multiplicity. -/
noncomputable section
open Matrix Finset Polynomial
namespace Unbiased
variable {D : Type*} [Fintype D] [DecidableEq D]

theorem same_char {A B U V : Mat D} (h : A * U = U * B) (inv : V * U = 1) :
    charpoly A = charpoly B := by
  let E : Mat D →+* Matrix D D ℂ[X] := (C : ℂ →+* ℂ[X]).mapMatrix
  have hu : (E V) * E U = 1 := by rw [← map_mul, inv, map_one]
  have hh : charmatrix A * E U = E U * charmatrix B := by
    change (Matrix.scalar D X - E A) * E U = E U * (Matrix.scalar D X - E B)
    rw [sub_mul,mul_sub,← map_mul, ← map_mul,h]
    have comm : Commute (Matrix.scalar D X) (E U) :=
      Matrix.scalar_commute _ (fun _ => Commute.all _ _) _
    rw [comm.eq]
  have e : charmatrix B = E V * (charmatrix A * E U) := by rw [hh,← mul_assoc,hu,one_mul]
  rw [charpoly, charpoly, e, det_mul, det_mul, mul_left_comm, ← det_mul, hu,det_one,mul_one]

theorem same_trace {A B U V : Mat D} (h : A * U = U * B) (inv : V * U = 1)
    (rinv : U * V = 1) (k : ℕ) : trace (A^k) = trace (B^k) := by
  have ht : A^k * U = U * B^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ',pow_succ',mul_assoc,ih,← mul_assoc,h,mul_assoc]
  calc
    _ = trace (A^k * (U*V)) := by rw [rinv,mul_one]
    _ = trace (V * (A^k * U)) := by rw [← mul_assoc,trace_mul_comm]
    _ = _ := by rw [ht,← mul_assoc,inv,one_mul]

def asDiag (d : D → ℝ) : Mat D := diagonal (fun i => (d i : ℂ))

theorem same_spectrum {A : Mat D} (h : A.IsHermitian) :
    charpoly A = charpoly (asDiag h.eigenvalues) ∧
    ∀ k : ℕ, trace (A^k) = trace ((asDiag h.eigenvalues)^k) := by
  let U : Mat D := h.eigenvectorUnitary
  have iv : star U * U = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
  have ri : U * star U = 1 := Unitary.coe_mul_star_self h.eigenvectorUnitary
  have spec : A = U * asDiag h.eigenvalues * star U := h.spectral_theorem
  have hm : A * U = U * asDiag h.eigenvalues := by
    calc
      _ = U * asDiag h.eigenvalues * star U * U := congrArg (· * U) spec
      _ = _ := by rw [mul_assoc,iv,mul_one]
  exact ⟨same_char hm iv,same_trace hm iv ri⟩

def powerSum (p : ℂ[X]) (k : ℕ) : ℂ := (p.roots.map (fun z => z^k)).sum

theorem powerSum_diag (d : D → ℂ) (k : ℕ) :
    powerSum (charpoly (diagonal d)) k = trace (diagonal d ^ k) := by
  rw [powerSum,diag_polynomial,diagonal_pow,trace_diagonal]
  have pr : (∏ i, (X - C (d i))).roots = (univ : Finset D).val.map d := by
    rw [roots_prod _ _ (prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero (d i))]
    simp only [roots_X_sub_C,Multiset.bind_singleton]
  rw [pr,Multiset.map_map]
  rfl

theorem powerSum_trace {A : Mat D} (h : A.IsHermitian) (k : ℕ) :
    powerSum A.charpoly k = trace (A^k) := by
  rw [(same_spectrum h).1,(same_spectrum h).2 k]
  exact powerSum_diag _ _

end Unbiased
