import Unbiased.Average
import Mathlib.Algebra.Module.BigOperators

/-! Linear averaging and a single fixed outcome. These identities also
identify conditional averages with actual finite marginal sums. -/
noncomputable section
namespace Unbiased
open Finset Function
variable {Ω I L R : Type*} [Fintype Ω] [Nonempty Ω]
  [Ring R] [Algebra ℝ R]

def mean (Ω R : Type*) [Fintype Ω] [Ring R] [Algebra ℝ R] : (Ω → R) →ₗ[ℝ] R where
  toFun F := freq Ω • ∑ a, F a
  map_add' := by
    intro A B
    simp only [Pi.add_apply,sum_add_distrib,smul_add]
  map_smul' := by
    intro c A
    simp only [Pi.smul_apply,← smul_sum,RingHom.id_apply,smul_smul,mul_comm (freq Ω) c]

theorem mean_const (P : R) : mean Ω R (fun _ => P) = P := by
  change freq Ω • (∑ _ : Ω, P) = _
  rw [sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,freq_size,one_smul]

omit [Nonempty Ω] in
theorem mean_apply (F : Ω → R) : mean Ω R F = freq Ω • ∑ a, F a := rfl

variable [Fintype I] [DecidableEq I] [Fintype L] [Nonempty L]

def pin (x : I) (b : L) : (Labels I L → R) →ₗ[ℝ] R where
  toFun F := mean (Labels I L) R (fun a => F (update a x b))
  map_add' := by
    intro A B
    simp only [mean_apply,Pi.add_apply,sum_add_distrib,smul_add]
  map_smul' := by
    intro c A
    simp only [mean_apply,Pi.smul_apply,← smul_sum,RingHom.id_apply,smul_smul,
      mul_comm (freq (Labels I L)) c]

omit [Nonempty L] in
theorem pin_apply (x : I) (b : L) (F : Labels I L → R) :
    pin x b F = mean (Labels I L) R (fun a => F (update a x b)) := rfl

theorem pin_const (x : I) (b : L) (P : R) :
    pin x b (fun _ => P) = P := mean_const P

omit [Nonempty L] in
theorem resample_sum (x : I) (F : Labels I L → R) :
    (∑ a, ∑ b, F (update a x b)) = (Fintype.card L:ℝ) • ∑ a, F a := by
  have h := Equiv.sum_comp (invol (L := L) x).toPerm (fun t => F t.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  simp only [sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,← smul_sum] at h
  exact h

omit [Nonempty L] in
theorem sum_pin (x : I) (F : Labels I L → R) :
    (∑ b, pin x b F) = (Fintype.card L:ℝ) • mean _ R F := by
  simp only [pin_apply,mean_apply,← smul_sum]
  rw [sum_comm,resample_sum,smul_smul,smul_smul,mul_comm]

theorem pin_as_sum [DecidableEq L] (x : I) (b : L) (F : Labels I L → R) :
    pin x b F = (Fintype.card L:ℝ) • (freq (Labels I L) •
      ∑ a ∈ univ.filter (fun a : Labels I L => a x = b), F a) := by
  classical
  let G (a : Labels I L) := if a x = b then F a else 0
  have hex : (∑ c, pin x c G) = pin x b F := by
    rw [sum_eq_single b]
    · simp [pin_apply,G]
    · intro c _ hn
      simp only [pin_apply,G,update_self,ite_eq_right hn,mean_const]
    · simp
  rw [← hex,sum_pin,mean_apply,sum_filter]

theorem factor_mean (x : I) (P : L → R) (norm : ∑ b, P b = 1)
    (F : Labels I L → R) (inv : ∀ a b, F (update a x b) = F a) :
    mean _ R (fun a => P (a x) * F a) = freq L • mean _ R F := by
  have h := resample_sum x (fun a : Labels I L => P (a x) * F a)
  simp only [update_self,inv,← sum_mul,norm,one_mul] at h
  rw [mean_apply,mean_apply,h,smul_smul,smul_smul,mul_right_comm,freq_size,one_mul]

end Unbiased
