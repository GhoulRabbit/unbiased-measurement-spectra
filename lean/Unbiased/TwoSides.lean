import Unbiased.Improvement

/-! An isoclinic compression can be reversed as soon as the
projections have equal trace. A trivial kernel suffices to
establish that trace identity. -/
noncomputable section
namespace Unbiased
open scoped ComplexOrder
variable {D : Type*} [Fintype D] [Nonempty D] [DecidableEq D]
  {P Q : Mat D} {c : ℝ}

theorem trace_sandwich (hp : P * P = P) (hc : P * Q * P = c • P) :
    (normalized D).tr (P * Q) = c * (normalized D).tr P := by
  have he := congrArg (normalized D).tr hc
  rwa [(normalized D).cyclic _ P,← mul_assoc,hp,map_smul,smul_eq_mul] at he

omit [DecidableEq D] [Nonempty D] in
theorem reverse_error (hq : Q * Q = Q) (hc : P * Q * P = c • P) :
    let W := Q * P * Q - c • Q
    Q * W = W ∧ P * W = 0 := by
  constructor
  · rw [mul_sub,← mul_assoc,← mul_assoc,hq,mul_smul_comm,hq]
  · rw [mul_sub,← mul_assoc,← mul_assoc,hc,smul_mul_assoc,mul_smul_comm,sub_self]

theorem same_size (np : P.PosSemidef) (nq : Q.PosSemidef)
    (hp : P * P = P) (hq : Q * Q = Q) (hn : Q ≠ 0) (hc : P * Q * P = c • P)
    (inj : ∀ {W : Mat D}, Q * W = W → P * W = 0 → W = 0) :
    (normalized D).tr Q = (normalized D).tr P := by
  have hs := trace_sandwich hp hc
  have non : c ≠ 0 := by
    intro he
    rw [he,zero_mul] at hs
    exact hn (inj hq ((overlap np nq).2 hs))
  obtain ⟨hu,hv⟩ := reverse_error hq hc
  have hr := trace_sandwich hq (sub_eq_zero.mp (inj hu hv))
  apply mul_left_cancel₀ non
  rw [← hr,← hs,(normalized D).cyclic]

theorem reverse_sandwich (np : P.PosSemidef) (nq : Q.PosSemidef)
    (hp : P * P = P) (hq : Q * Q = Q)
    (mass : (normalized D).tr Q = (normalized D).tr P)
    (hc : P * Q * P = c • P) : Q * P * Q = c • Q := by
  let W := Q * P * Q - c • Q
  have self : star W = W := by
    have p : star P = P := np.isHermitian.eq
    have q : star Q = Q := nq.isHermitian.eq
    unfold W
    rw [star_sub,star_mul,star_mul,star_smul,star_trivial c,p,q,← mul_assoc]
  have nil : (normalized D).tr W = 0 := by
    unfold W
    rw [map_sub,(normalized D).cyclic _ Q,← mul_assoc,hq,(normalized D).cyclic Q P,
      trace_sandwich hp hc,map_smul,smul_eq_mul,mass,sub_self]
  have hu : Q * W = W := (reverse_error hq hc).1
  have hv : P * W = 0 := (reverse_error hq hc).2
  have sq : W * W = -(c • W) := by
    change (Q * P * Q - c • Q) * W = _
    rw [sub_mul,mul_assoc,hu,mul_assoc,hv,mul_zero,smul_mul_assoc,hu,zero_sub]
  apply sub_eq_zero.mp
  apply (normalized D).faithful W
  rw [self,sq,map_neg,map_smul,nil,smul_zero,neg_zero]

end Unbiased
