import LiftProof.Major
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fin.Tuple.Sort

/-! Orthogonal changes of coordinates and a sorted real spectral resolution. -/
noncomputable section
open Matrix Finset
namespace Lift96
variable {n : ℕ}

def Orth (R : Mat n) : Prop := Rᵀ * R = 1 ∧ R * Rᵀ = 1

theorem Orth.tr {R : Mat n} (h : Orth R) : Orth Rᵀ := by
  simpa only [Orth, transpose_transpose] using And.intro h.2 h.1

theorem Orth.mul {U V : Mat n} (hu : Orth U) (hv : Orth V) : Orth (U*V) := by
  unfold Orth
  rw [transpose_mul,Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hu.1,one_mul,hv.1,
    Matrix.mul_assoc U, ← Matrix.mul_assoc V,hv.2,one_mul,hu.2]
  exact ⟨rfl,rfl⟩

theorem Orth.cols {R : Mat n} (h : Orth R) (j : Fin n) : ∑ i, R i j ^ 2 = 1 := by
  have k := congrArg (fun A : Mat n => A j j) h.1
  simpa only [Matrix.mul_apply, transpose_apply, Matrix.one_apply_eq,pow_two] using k

theorem Orth.rows {R : Mat n} (h : Orth R) (j : Fin n) : ∑ i, R j i ^ 2 = 1 :=
  h.tr.cols j

def reorder (p : Equiv.Perm (Fin n)) (X : Mat n) : Mat n := X.submatrix p p

theorem reindex_one (p : Equiv.Perm (Fin n)) :
    (1 : Mat n).submatrix p p = 1 := by
  ext i j
  simp [submatrix_apply, Matrix.one_apply]

theorem Orth.perm {R : Mat n} (h : Orth R) (p q : Equiv.Perm (Fin n)) :
    Orth (R.submatrix p q) := by
  unfold Orth
  rw [transpose_submatrix, submatrix_mul_equiv,submatrix_mul_equiv,
    h.1,h.2,reindex_one,reindex_one]
  exact ⟨rfl,rfl⟩

def resolution (A : Mat n) (x : Vec n) (U : Mat n) : Prop :=
  Antitone x ∧ Orth U ∧ A = U * diagonal x * Uᵀ

theorem resolution.change {A : Mat n} {x : Vec n} {U : Mat n}
    (h : resolution A x U) (p : Equiv.Perm (Fin n)) :
    resolution (reorder p A) x (U.submatrix p (Equiv.refl _)) := by
  refine ⟨h.1,h.2.1.perm _ _,?_⟩
  let e := Equiv.refl (Fin n)
  have he : (diagonal x).submatrix e e = diagonal x :=
    submatrix_diagonal_equiv x e
  change A.submatrix p p = U.submatrix p e * diagonal x * (U.submatrix p e)ᵀ
  conv_rhs => rw [← he, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]
  rw [h.2.2]

theorem perm_desc (x : Vec n) : ∃ p : Equiv.Perm (Fin n), Antitone (x ∘ p) := by
  let f : Fin n → ℝ := fun i => -x i
  refine ⟨Tuple.sort f,?_⟩
  intro i j hij
  exact neg_le_neg_iff.mp (Tuple.monotone_sort f hij)

theorem exists_res {A : Mat n} (h : A.IsHermitian) :
    ∃ x U, resolution A x U := by
  let V : Mat n := h.eigenvectorUnitary
  have hv : Orth V := by
    exact ⟨by simpa only [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial]
                using! Unitary.coe_star_mul_self h.eigenvectorUnitary,
           by simpa only [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial]
                using! Unitary.coe_mul_star_self h.eigenvectorUnitary⟩
  let a := h.eigenvalues
  have ha : A = V * diagonal a * Vᵀ := by
    simpa only [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial,
      RCLike.ofReal_real_eq_id,Function.id_comp] using! h.spectral_theorem
  obtain ⟨p,hp⟩ := perm_desc a
  let e := Equiv.refl (Fin n)
  refine ⟨a ∘ p,V.submatrix e p,hp,hv.perm _ _,?_⟩
  rw [← submatrix_diagonal_equiv, transpose_submatrix,
    submatrix_mul_equiv,submatrix_mul_equiv,← ha]
  rfl

theorem trace_res {A : Mat n} {x : Vec n} {U : Mat n}
    (h : resolution A x U) : A.trace = ∑ i, x i := by
  rw [h.2.2,trace_mul_cycle,h.2.1.1,one_mul,trace_diagonal]

end Lift96
