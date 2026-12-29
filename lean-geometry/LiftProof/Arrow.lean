import LiftProof.Ball
/-! An affine symmetric pencil in the original variables for the Euclidean ball. -/
noncomputable section
namespace Lift96
open Finset Matrix
variable {k : ℕ}

def DirectSpectra (S : Set (Vec k)) : Prop :=
  ∃ (d : ℕ) (A : Mat d) (L : Vec k →ₗ[ℝ] Mat d),
    (∀ x, (A + L x).IsHermitian) ∧ S = {x | (A + L x).PosSemidef}

def off (v : Vec k) : Mat (k+1) := Matrix.of fun i j =>
  (if i = Fin.last k then extend v 0 j else 0) +
  (if j = Fin.last k then extend v 0 i else 0)

theorem extend_zero (v : Vec k) (i : Fin k) : extend v 0 i.castSucc = v i :=
  congrFun (drop_extend v 0) i

theorem off_apply (v : Vec k) (i j : Fin k) : off v i.castSucc j.castSucc = 0 := by
  simp [off]

theorem off_row (v : Vec k) (i : Fin k) : off v (Fin.last k) i.castSucc = v i := by
  simp [off,extend_zero]

theorem off_col (v : Vec k) (i : Fin k) : off v i.castSucc (Fin.last k) = v i := by
  simp [off,extend_zero]

theorem off_last (v : Vec k) : off v (Fin.last k) (Fin.last k) = 0 := by
  simp [off]

def arrows (k : ℕ) : Vec k →ₗ[ℝ] Mat (k+1) where
  toFun := off
  map_add' v w := by
    ext i j
    refine Fin.lastCases ?_ (fun a => ?_) i <;>
      refine Fin.lastCases ?_ (fun b => ?_) j <;>
      simp [off_apply,off_row,off_col,off_last]
  map_smul' c v := by
    ext i j
    refine Fin.lastCases ?_ (fun a => ?_) i <;>
      refine Fin.lastCases ?_ (fun b => ?_) j <;>
      simp [off_apply,off_row,off_col,off_last]

def arrow (v : Vec k) : Mat (k+1) := 1 + off v

theorem arrow_herm (v : Vec k) : (arrow v).IsHermitian := by
  unfold IsHermitian
  ext i j
  simp only [arrow,Matrix.add_apply,conjTranspose_apply,
    star_trivial,off,Matrix.of_apply]
  rw [add_comm (if j = _ then _ else _)]
  simp [Matrix.one_apply,eq_comm]

theorem off_vector (v : Vec k) (x : Vec (k+1)) :
    off v *ᵥ x = extend (x (Fin.last k) • v) (score v (drop x)) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [extend_last,mulVec,dotProduct,Fin.sum_univ_castSucc]
    simp only [off_last,zero_mul,add_zero,off_row,score,drop]
  · rw [mulVec,dotProduct,Fin.sum_univ_castSucc]
    simp [off_col,off_apply,extend,mul_comm]

theorem arrow_eval (v : Vec k) (x : Vec (k+1)) :
    star x ⬝ᵥ (arrow v *ᵥ x) =
      squares (drop x + x (Fin.last k) • v) + x (Fin.last k)^2 * (1-squares v) := by
  rw [star_trivial,arrow,add_mulVec,one_mulVec,off_vector,dotProduct_add]
  change score x x + score x (extend (x (Fin.last k) • v) (score v (drop x))) = _
  rw [score_step,score_step,drop_extend,extend_last]
  have h (y : Vec k) (t : ℝ) : squares (y + t • v) =
      score y y + score y (t • v) + t * score v y + t^2 * squares v := by
    unfold squares score
    simp only [mul_sum,← sum_add_distrib,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact sum_congr rfl fun _ _ => by ring
  rw [h]
  ring

theorem arrow_psd (v : Vec k) : (arrow v).PosSemidef ↔ squares v ≤ 1 := by
  constructor
  · intro h
    have H := h.dotProduct_mulVec_nonneg (extend (-v) 1)
    rw [arrow_eval,drop_extend,extend_last,one_smul,neg_add_cancel] at H
    simpa [squares] using H
  · intro h
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨arrow_herm v,fun x => ?_⟩
    rw [arrow_eval]
    exact add_nonneg (squares_pos _) (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr h))

theorem direct_two (k : ℕ) : DirectSpectra (K 2 k) := by
  let c : Vec k := fun _ => -1
  let L := (2:ℝ) • arrows k
  have he (u : Vec k) : arrow c + L u = arrow (radial u) := by
    have hr : radial u = c + (2:ℝ) • u := by
      funext i
      simp [radial,c]
      ring
    change 1 + arrows k c + (2:ℝ) • arrows k u = 1 + arrows k (radial u)
    rw [hr,map_add,map_smul,add_assoc]
  refine ⟨k+1,arrow c,L,fun x => by rw [he]; exact arrow_herm _,?_⟩
  ext u
  change u ∈ K 2 k ↔ (arrow c + L u).PosSemidef
  rw [he,arrow_psd,body_ball]

end Lift96
