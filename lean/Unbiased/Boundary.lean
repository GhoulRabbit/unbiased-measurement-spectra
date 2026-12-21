import Unbiased.Projection
import Unbiased.Equivalence

/-! One polynomial and one filter work for all the outcome strings. -/
noncomputable section
namespace Unbiased
open Finset Polynomial
variable {I L D : Type*} [Fintype I]
  [Fintype L] [Nonempty L] [DecidableEq L]
  [Fintype D] [Nonempty D] [DecidableEq D]

def supportPoly (L : Type*) [Fintype L] (w : I → ℝ) :=
  weightedTarget (Fintype.card L) w (univ : Finset I).toList

def values (L : Type*) [Fintype L] [DecidableEq L] (w : I → ℝ) :=
  refValues L w (univ : Finset I).toList

omit [Nonempty L] in
theorem support_diag (L : Type*) [Fintype L] [DecidableEq L] (w : I → ℝ) :
    supportPoly L w = (asDiag (values L w)).charpoly := (ref_char _ _ _).symm

theorem support_largest (L : Type*) [Fintype L] [DecidableEq L] [Nonempty L]
    (w : I → ℝ) : ∃ z, Largest (supportPoly L w) z := by
  rw [support_diag L w]
  exact has_largest (diag_star _)

def peak (L : Type*) [Fintype L] [DecidableEq L] [Nonempty L] (w : I → ℝ) : ℝ :=
  (support_largest L w).choose

theorem peak_spec (L : Type*) [Fintype L] [DecidableEq L] [Nonempty L] (w : I → ℝ) :
    Largest (supportPoly L w) (peak L w) := (support_largest L w).choose_spec

def otherRoots (L : Type*) [Fintype L] [Nonempty L] [DecidableEq L] (w : I → ℝ) :=
  ((univ.image (diag_star (values L w)).eigenvalues).erase (peak L w)).toList

theorem trace_filter {A B : Mat D}
    (mom : ∀ m : ℕ, (normalized D).tr (A^m) = (normalized D).tr (B^m))
    (z : ℝ) (t : List ℝ) (m : ℕ) :
    (normalized D).tr (A^m * isolate A z t) =
      (normalized D).tr (B^m * isolate B z t) := by
  induction t generalizing m with
  | nil => simp only [isolate,mul_one,mom]
  | cons b t ih =>
    simp only [isolate,mul_smul_comm,mul_sub,← mul_assoc,← pow_succ,
      map_smul,map_sub,ih]

namespace Measurements
variable [DecidableEq I] (M : Measurements I L D)

abbrev pencil (w : I → ℝ) := weighted M.op w univ

def top (w : I → ℝ) : Labels I L → Mat D :=
  isolate (M.pencil w) (peak L w) (otherRoots L w)

omit [DecidableEq I] [DecidableEq L] [Nonempty L] [Nonempty D] in
theorem pencil_hermitian (w : I → ℝ) (a : Labels I L) :
    (M.pencil w a).IsHermitian := by
  rw [pencil,weighted_apply]
  exact M.weighted_hermitian a w univ

theorem pencil_moments (h : M.Algebraic) (hk : 2 ≤ Fintype.card I)
    (w : I → ℝ) (a : Labels I L) (m : ℕ) :
    (normalized D).tr (M.pencil w a ^ m) =
      (normalized L).tr (asDiag (values L w) ^ m) := by
  have step := (M.selected_laws h a).real_moments
    (fun x => M.trace_outcome h hk x (a x)) w (univ : Finset I).toList (nodup_toList _) m
  rw [toList_toFinset] at step
  rw [pencil,weighted_apply]
  exact step

theorem pencil_root (h : M.Algebraic) (hk : 2 ≤ Fintype.card I)
    (w : I → ℝ) (a : Labels I L) (z : ℝ) :
    (M.pencil w a).charpoly.IsRoot (z:ℂ) ↔ (supportPoly L w).IsRoot (z:ℂ) := by
  obtain ⟨r,hr,all⟩ := M.all_weights hk h
  have ne : r ≠ 0 := by
    intro er
    exact (Fintype.card_pos (α := D)).ne' (by rw [hr.1,er,zero_mul])
  have hp := all a w univ.toList (nodup_toList _)
  rw [toList_toFinset] at hp
  rw [pencil,weighted_apply,hp,power_root_iff ne]
  rfl

theorem top_spec (h : M.Algebraic) (hk : 2 ≤ Fintype.card I)
    (w : I → ℝ) (a : Labels I L) :
    TopProjection (M.pencil w a) (peak L w) (M.top w a) := by
  have hz := peak_spec L w
  have root : Largest (M.pencil w a).charpoly (peak L w) :=
    ⟨(M.pencil_root h hk w a _).mpr hz.1,fun y hy =>
      hz.2 y ((M.pencil_root h hk w a y).mp hy)⟩
  rw [top,isolate_evaluation]
  apply isolate_top (M.pencil_hermitian w a) root
  · simp [otherRoots]
  intro y hy hne
  rw [M.pencil_root h hk,support_diag L w,root_iff (diag_star _)] at hy
  obtain ⟨j,hj⟩ := hy
  exact mem_toList.mpr (mem_erase.mpr ⟨hne,mem_image.mpr ⟨j,mem_univ _,hj⟩⟩)

theorem top_mass (h : M.Algebraic) (hk : 2 ≤ Fintype.card I)
    (w : I → ℝ) (a b : Labels I L) :
    (normalized D).tr (M.top w a) = (normalized D).tr (M.top w b) := by
  have h0 := trace_filter (fun m => (M.pencil_moments h hk w a m).trans
    (M.pencil_moments h hk w b m).symm) (peak L w) (otherRoots L w) 0
  simp only [pow_zero,one_mul] at h0
  rw [top,isolate_evaluation,isolate_evaluation]
  exact h0

end Measurements
end Unbiased
