import Unbiased.Concrete
import Unbiased.Ensemble

/-! Averaging over strings with one independent choice at each setting. -/
noncomputable section
open Finset Function
namespace Unbiased

variable {Ω R I L : Type*} [Fintype Ω] [Nonempty Ω]
  [Ring R] [Algebra ℝ R] [StarRing R]

def average (Ω : Type*) [Fintype Ω] [Nonempty Ω] (τ : State R) : State (Ω → R) where
  tr :=
    { toFun Z := freq Ω * ∑ ω, τ.tr (Z ω)
      map_add' := by
        intro A B
        simp only [Pi.add_apply,map_add,sum_add_distrib,mul_add]
      map_smul' := by
        intro a Z
        simp only [Pi.smul_apply,map_smul, RingHom.id_apply, smul_eq_mul, ← mul_sum]
        ring }
  cyclic := by
    intro A B
    change freq Ω * (∑ ω, τ.tr (A ω * B ω)) = freq Ω * (∑ ω, τ.tr (B ω * A ω))
    exact congrArg _ (sum_congr rfl fun _ _ => τ.cyclic _ _)
  normalized := by
    change freq Ω * ∑ _ : Ω, τ.tr 1 = 1
    simp only [τ.normalized, sum_const, card_univ,nsmul_eq_mul,mul_one,freq_size]
  positive := by
    intro X
    exact mul_nonneg (freq_pos Ω).le (sum_nonneg fun ω _ => τ.positive (X ω))
  faithful := by
    intro X h
    change freq Ω * ∑ ω, τ.tr (star (X ω) * X ω) = 0 at h
    funext ω
    exact τ.faithful _ ((sum_eq_zero_iff_of_nonneg (fun w _ => τ.positive (X w))).mp
      ((mul_eq_zero.mp h).resolve_left (freq_pos Ω).ne') ω (mem_univ _))

theorem avg_apply (τ : State R) (Z : Ω → R) :
    (average Ω τ).tr Z = freq Ω * ∑ ω, τ.tr (Z ω) := rfl

variable [Fintype I] [DecidableEq I] [Fintype L] [Nonempty L]
abbrev Labels (I L : Type*) := I → L

def exchange (x : I) (p : Labels I L × L) : Labels I L × L :=
  (update p.1 x p.2, p.1 x)

omit [Fintype I] [Fintype L] [Nonempty L] in
theorem invol (x : I) : Function.Involutive (exchange (L := L) x) := by
  rintro ⟨a,b⟩
  simp [exchange]

omit [Nonempty L] in
theorem resample (x : I) (f : Labels I L → ℝ) :
    (∑ a, ∑ b, f (update a x b)) = (Fintype.card L:ℝ) * ∑ a, f a := by
  have h := Equiv.sum_comp (invol (L := L) x).toPerm (fun t => f t.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum] at h
  exact h

def selected (P : I → L → R) (x : I) (a : Labels I L) : R := P x (a x)

theorem remove_factor (τ : State R) (P : I → L → R) (hP : ∀ x, ∑ b, P x b = 1)
    (x : I) (Z : Labels I L → R) (hz : ∀ a b, Z (update a x b) = Z a) :
    (average _ τ).tr (selected P x * Z) = freq L * (average _ τ).tr Z := by
  have one (a : Labels I L) :
      (∑ b, τ.tr ((selected P x * Z) (update a x b))) = τ.tr (Z a) := by
    simp only [Pi.mul_apply,selected, update_self,hz,← map_sum,← sum_mul,hP,one_mul]
  have h := resample x (fun a => τ.tr ((selected P x * Z) a))
  simp_rw [one] at h
  rw [avg_apply,avg_apply,h]
  calc
    _ = freq (Labels I L) * (∑ a, τ.tr ((selected P x * Z) a)) * (freq L * Fintype.card L) := by
      rw [freq_size,mul_one]
    _ = _ := by ring

end Unbiased
