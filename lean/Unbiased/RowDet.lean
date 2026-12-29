import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Algebra.Polynomial.Derivative

/-! An exact determinant update proved by row operations, even when
the diagonal has repeated entries. -/
noncomputable section
namespace Unbiased
open Matrix Finset Polynomial
variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

theorem unit_row (i : I) (v : I → R) :
    det (updateRow (1 : Matrix I I R) i v) = v i := by
  have e : (∑ k, (v k) • (1 : Matrix I I R) k) = v := by
    funext j
    simp [Finset.sum_apply,Matrix.one_apply]
  simpa only [e,det_one,smul_eq_mul,mul_one] using
    det_updateRow_sum (1 : Matrix I I R) i v

theorem single_row (d v : I → R) (i : I) :
    det (updateRow (diagonal d) i v) = v i * ∏ j ∈ univ.erase i, d j := by
  let u : I → R := fun j => if j=i then 1 else d j
  have e : updateRow (diagonal d) i v =
      diagonal u * updateRow (1 : Matrix I I R) i v := by
    ext j k
    rw [diagonal_mul]
    by_cases h : j=i
    · subst j
      rw [updateRow_self, updateRow_self]
      simp [u]
    rw [updateRow_ne h,updateRow_ne h]
    simp [u,h,diagonal_apply,Matrix.one_apply,mul_ite]
  rw [e, det_mul, det_diagonal, unit_row, mul_comm, ← univ.mul_prod_erase u (mem_univ i)]
  simp only [u,ite_true,one_mul]
  congr 1
  exact prod_congr rfl fun j hj => ite_eq_right (mem_erase.mp hj).1

def raised (d v : I → R) (J : Finset I) : Matrix I I R :=
  Matrix.of fun i j => diagonal d i j + if i ∈ J then v j else 0

omit [Fintype I] in
theorem raise_one (d v : I → R) {J : Finset I} {i : I} (hi : i ∉ J) :
    raised d v (insert i J) = updateRow (raised d v J) i (raised d v J i + v) := by
  ext j k
  by_cases h : j=i
  · subst j
    rw [updateRow_self]
    simp [raised,hi]
  rw [updateRow_ne h]
  simp [raised,h]

omit [Fintype I] in
theorem raised_empty (d v : I → R) : raised d v ∅ = diagonal d := by
  ext i j
  simp [raised]

theorem fixed_row (d v : I → R) (i : I) (J : Finset I) (hi : i ∉ J) :
    det (updateRow (raised d v J) i v) = det (updateRow (diagonal d) i v) := by
  induction J using Finset.induction_on with
  | empty => rw [raised_empty]
  | @insert x J hx ih =>
    have ne : x ≠ i := fun h => hi (by rw [h]; exact mem_insert_self _ _)
    let A := updateRow (raised d v J) i v
    have eq : updateRow (raised d v (insert x J)) i v = updateRow A x (A x + A i) := by
      rw [raise_one d v hx]
      unfold A
      ext j k
      by_cases h : j=x
      · subst j
        rw [updateRow_ne ne,updateRow_self,updateRow_self,updateRow_ne ne,updateRow_self]
      rw [updateRow_ne h]
      by_cases h' : j=i
      · subst j
        rw [updateRow_self,updateRow_self]
      rw [updateRow_ne h',updateRow_ne h',updateRow_ne h]
    rw [eq,det_updateRow_add_self _ ne]
    exact ih (notMem_mono (subset_insert _ _) hi)

theorem raised_det (d v : I → R) (J : Finset I) :
    det (raised d v J) = (∏ j, d j) + ∑ i ∈ J, v i * ∏ j ∈ univ.erase i, d j := by
  induction J using Finset.induction_on with
  | empty => rw [raised_empty,det_diagonal,sum_empty,add_zero]
  | @insert x J hx ih =>
    rw [raise_one d v hx,det_updateRow_add,updateRow_eq_self,ih,fixed_row d v x J hx,
      single_row, sum_insert hx]
    ac_rfl

theorem diag_polynomial (a : I → R) :
    charpoly (diagonal a) = ∏ i, (X - C (a i)) := by
  have e : charmatrix (diagonal a) = diagonal (fun i => X - C (a i)) := by
    apply Matrix.ext
    intro i j
    by_cases h : i=j
    · subst j; simp
    · simp [Matrix.charmatrix_apply_ne _ _ _ h,diagonal_apply_ne _ h]
  rw [charpoly,e,det_diagonal]

theorem deriv_diagonal (a : I → R) :
    derivative (charpoly (diagonal a)) =
      ∑ i, ∏ j ∈ univ.erase i, (X - C (a j)) := by
  rw [diag_polynomial]
  have h : derivative (∏ i, (X - C (a i))) =
      ∑ i, (∏ j ∈ univ.erase i, (X - C (a j))) * derivative (X-C (a i)) :=
    Polynomial.derivative_prod (s := (univ : Finset I).val) (f := fun i => X-C (a i))
  rw [h]
  simp

def flatMatrix (I : Type*) (q : R) : Matrix I I R := Matrix.of fun _ _ => q

theorem rank_one_step (a : I → R) (q : R) :
    charpoly (diagonal a + flatMatrix I q) =
      charpoly (diagonal a) - C q * derivative (charpoly (diagonal a)) := by
  have e : charmatrix (diagonal a + flatMatrix I q) =
      raised (fun i => X-C (a i)) (fun _ => -C q) univ := by
    apply Matrix.ext
    intro i j
    by_cases h : i=j
    · subst j
      simp [flatMatrix, raised, sub_eq_add_neg,add_comm,add_left_comm]
    · simp [Matrix.charmatrix_apply_ne _ _ _ h, raised, flatMatrix,diagonal_apply_ne _ h]
  rw [charpoly, e, raised_det, deriv_diagonal, diag_polynomial, sub_eq_add_neg,
    ← neg_mul, mul_sum]

end Unbiased
