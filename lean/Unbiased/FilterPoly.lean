import Unbiased.AffinePowers

/-! Polynomial spectral filters using only linear factors. The
construction works for repeated eigenvalues and signed weights. -/
noncomputable section
namespace Unbiased

variable {R : Type*} [Ring R] [Algebra ℝ R]

def isolate (A : R) (z : ℝ) : List ℝ → R
  | [] => 1
  | b :: t => (z-b)⁻¹ • (A * isolate A z t - b • isolate A z t)

theorem isolate_evaluation {Ω : Type*} (A : Ω → R) (z : ℝ) (t : List ℝ) (ω : Ω) :
    isolate A z t ω = isolate (A ω) z t := by
  induction t with
  | nil => rfl
  | cons b t ih =>
    rw [isolate,isolate,Pi.smul_apply,Pi.sub_apply,Pi.smul_apply,Pi.mul_apply,ih]

theorem isolate_action {A V : R} {a : ℝ} (h : A * V = a • V)
    (z : ℝ) (t : List ℝ) :
    isolate A z t * V = (t.map (fun b => (z-b)⁻¹ * (a-b))).prod • V := by
  induction t with
  | nil => simp [isolate]
  | cons b t ih =>
    rw [isolate,smul_mul_assoc,sub_mul,mul_assoc,smul_mul_assoc,ih,
      mul_smul_comm,h,smul_smul,smul_smul,← sub_smul,smul_smul,
      List.map_cons,List.prod_cons]
    congr 1
    ring

theorem isolate_preserves {A V : R} {z : ℝ} (h : A * V = z • V)
    (t : List ℝ) (ne : z ∉ t) : isolate A z t * V = V := by
  induction t with
  | nil => simp [isolate]
  | cons b t ih =>
    have hb : z ≠ b := fun e0 => ne (by simp [e0])
    have nt : z ∉ t := fun ht => ne (List.mem_cons_of_mem _ ht)
    rw [isolate,smul_mul_assoc,sub_mul,mul_assoc,smul_mul_assoc,ih nt,h,
      ← sub_smul,smul_smul,inv_mul_cancel₀ (sub_ne_zero.mpr hb),one_smul]

theorem isolate_kills {A V : R} {a : ℝ} (h : A * V = a • V)
    (z : ℝ) (t : List ℝ) (ha : a ∈ t) : isolate A z t * V = 0 := by
  rw [isolate_action h,List.prod_eq_zero (List.mem_map.mpr
    ⟨a,ha,by simp⟩),zero_smul]

theorem isolate_comm (A : R) (z : ℝ) (t : List ℝ) :
    isolate A z t * A = A * isolate A z t := by
  induction t with
  | nil => simp [isolate]
  | cons b t ih =>
    rw [isolate,smul_mul_assoc,sub_mul,mul_assoc,smul_mul_assoc,ih,mul_smul_comm,mul_sub,
      mul_smul_comm]

variable [StarRing R] [StarModule ℝ R]
theorem isolate_star {A : R} (h : star A = A) (z : ℝ) (t : List ℝ) :
    star (isolate A z t) = isolate A z t := by
  induction t with
  | nil => simp [isolate]
  | cons b t ih =>
    rw [isolate,star_smul,star_sub,star_mul,star_smul,star_trivial b,star_trivial ((z-b)⁻¹),
      ih,h,isolate_comm]

namespace Measurements
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [Nonempty L]
  [Fintype D] [DecidableEq D] (M : Measurements I L D)

theorem pin_filter (h : M.Algebraic) (x : I) (w : I → ℝ) (S : Finset I)
    (z : ℝ) (t : List ℝ) (m : ℕ) : AffineMean x (M.effect x)
      (weighted M.op w S ^ m * isolate (weighted M.op w S) z t) := by
  induction t generalizing m with
  | nil => rw [isolate,mul_one]; exact M.pin_power h x w S m
  | cons b t ih =>
    rw [isolate,mul_smul_comm,mul_sub,← mul_assoc,← pow_succ,mul_smul_comm,
      sub_eq_add_neg _ (b • (_ : Labels I L → Mat D)),← neg_smul]
    exact ((ih (m+1)).add ((ih m).smul _)).smul _

theorem pin_isolate (h : M.Algebraic) (x : I) (w : I → ℝ) (S : Finset I)
    (z : ℝ) (t : List ℝ) : AffineMean x (M.effect x)
      (isolate (weighted M.op w S) z t) := by
  have h0 := M.pin_filter h x w S z t 0
  rwa [pow_zero,one_mul] at h0

end Measurements
end Unbiased
