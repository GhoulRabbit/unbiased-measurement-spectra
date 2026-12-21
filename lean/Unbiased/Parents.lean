import Unbiased.Boundary

/-! Parents and the actual sums of their effects over strings that
report a prescribed outcome at a given setting. -/
noncomputable section
namespace Unbiased
open Finset
open scoped ComplexOrder

variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  [Fintype D] [DecidableEq D]

abbrev Reports (I L D : Type*) := Labels I L → Mat D

structure Parent (G : Reports I L D) : Prop where
  positive : ∀ a, (G a).PosSemidef
  total : ∑ a, G a = 1

def marginal (x : I) (b : L) (G : Reports I L D) :=
  ∑ a ∈ univ.filter (fun a : Labels I L => a x = b), G a

omit [DecidableEq D] [Fintype D] in
theorem total_marginal (G : Reports I L D) (x : I) :
    (∑ b, marginal x b G) = ∑ a, G a :=
  sum_fiberwise (univ : Finset (Labels I L)) (fun a => a x) G

omit [DecidableEq D] [Fintype D] in
theorem marginal_smul (G : Reports I L D) (x : I) (b : L) (c : ℝ) :
    marginal x b (c • G) = c • marginal x b G := by
  simp only [marginal,Pi.smul_apply,smul_sum]

omit [DecidableEq D] [Fintype D] in
theorem marginal_add (G H : Reports I L D) (x : I) (b : L) :
    marginal x b (G+H) = marginal x b G + marginal x b H := by
  simp only [marginal,Pi.add_apply,sum_add_distrib]

def channel (n : ℕ) (v : ℝ) (P : Mat D) : Mat D :=
  v • P + ((1-v) / ((n:ℝ)-1)) • (1-P)

omit [Fintype D] in
theorem channel_mix (n : ℕ) (P : Mat D) (u v a b : ℝ) (ab : a+b=1) :
    channel n (a*u+b*v) P = a • channel n u P + b • channel n v P := by
  unfold channel
  have h : (1-(a*u+b*v)) / ((n:ℝ)-1) =
      a * ((1-u) / ((n:ℝ)-1)) + b * ((1-v) / ((n:ℝ)-1)) := by
    rw [← mul_div_assoc,← mul_div_assoc,← add_div]
    congr 1
    linarith
  rw [h,add_smul,add_smul,smul_add,smul_add]
  simp only [smul_smul]
  abel

namespace Measurements
variable (M : Measurements I L D)

def Exact (u : I → ℝ) : Prop := ∃ G : Reports I L D, Parent G ∧
  ∀ x b, marginal x b G = channel (Fintype.card L) (u x) (M.effect x b)

def Dominates (u : I → ℝ) : Prop := ∃ G : Reports I L D, Parent G ∧
  ∀ x b, (marginal x b G - u x • M.effect x b).PosSemidef

variable [Nonempty D]
def score (G : Reports I L D) (x : I) : ℝ :=
  ∑ b, (normalized D).tr (M.effect x b * marginal x b G)

theorem score_sum (G : Reports I L D) (x : I) :
    M.score G x = ∑ a, (normalized D).tr (M.effect x (a x) * G a) := by
  rw [score,← sum_fiberwise (g := fun a : Labels I L => a x) univ
    (fun a => (normalized D).tr (M.effect x (a x) * G a))]
  refine sum_congr rfl fun b _ => ?_
  rw [marginal,mul_sum,map_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [(mem_filter.mp ha).2]

theorem score_pencil (G : Reports I L D) (w : I → ℝ) :
    (∑ x, w x * M.score G x) =
    ∑ a, (normalized D).tr (M.pencil w a * G a) := by
  simp only [score_sum,pencil,weighted_apply, Finset.mul_sum, sum_mul, smul_mul_assoc,
    map_sum,map_smul,smul_eq_mul]
  rw [sum_comm]

theorem exact_score (hp : M.Projective) {G : Reports I L D} {u : I → ℝ}
    (he : ∀ x b, marginal x b G = channel (Fintype.card L) (u x) (M.effect x b)) :
    M.score G = u := by
  funext x
  have hm (b : L) : M.effect x b * marginal x b G = u x • M.effect x b := by
    rw [he,channel,mul_add,mul_smul_comm,mul_smul_comm,hp,mul_sub,
      mul_one,hp,sub_self,smul_zero,add_zero]
  rw [score,← map_sum,sum_congr rfl (fun b _ => hm b),← smul_sum,
    M.complete,map_smul,smul_eq_mul,(normalized D).normalized,mul_one]

end Measurements
end Unbiased
