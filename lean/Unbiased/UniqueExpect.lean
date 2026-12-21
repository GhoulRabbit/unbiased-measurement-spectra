import Unbiased.TopRank

noncomputable section
namespace Unbiased.Measurements
open scoped ComplexOrder
variable {D : Type*} [Fintype D] [Nonempty D] [DecidableEq D]
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [Nonempty L]
    [DecidableEq L] (M : Measurements I L D)

theorem supported_on_top (h : M.Algebraic) (hk : 2 ≤ Fintype.card I)
    {w : I → ℝ} {a : Labels I L} {T : Mat D} (s : Density T)
    (hit : ∑ i, w i * M.expect a T i = peak L w) : M.top w a * T = T := by
  have t := M.top_spec h hk w a
  apply t.whole
  rw [eval_pencil] at hit
  have z := (overlap t.upper s.positive).2
  have zero : (peak L w • (1 : Mat D) - M.pencil w a) * T = 0 := by
    apply z
    rw [sub_mul,smul_mul_assoc,one_mul,map_sub,map_smul,smul_eq_mul,s.mass,mul_one,hit,sub_self]
  rw [sub_mul,smul_mul_assoc,one_mul] at zero
  exact (sub_eq_zero.mp zero).symm

theorem unique_expect (h : M.Algebraic) (hk : 2 ≤ Fintype.card I)
    {w : I → ℝ} {j : I} (hj : 0 < w j) (a : Labels I L) {T U : Mat D}
    (s : Density T) (r : Density U)
    (ht : ∑ i, w i * M.expect a T i = peak L w)
    (hu : ∑ i, w i * M.expect a U i = peak L w) : M.expect a T = M.expect a U := by
  funext i
  obtain ⟨c,hc⟩ := M.top_scalar h hk a hj i
  have val (V : Mat D) (d : Density V) (hv : M.top w a * V = V) :
      M.expect a V i = c := by
    have right : V * M.top w a = V := by
      have e := congrArg star hv
      have v : star V = V := d.positive.isHermitian.eq
      have z : star (M.top w a) = M.top w a := (M.top_spec h hk w a).positive.isHermitian.eq
      rw [star_mul,v,z] at e
      exact e
    have e := congrArg (fun X => (normalized D).tr (X * V)) hc
    dsimp only at e
    rw [mul_assoc _ (M.top w a) V,hv,mul_assoc,(normalized D).cyclic,
      mul_assoc,right,smul_mul_assoc,hv,map_smul,smul_eq_mul,d.mass,mul_one] at e
    exact e
  exact (val T s (M.supported_on_top h hk s ht)).trans
    (val U r (M.supported_on_top h hk r hu)).symm
end Unbiased.Measurements
