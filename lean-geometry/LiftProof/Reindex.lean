import LiftProof.Suppression
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Fin.Basic

/-! Symmetry in all weights, including weights with arbitrary signs. -/
noncomputable section
namespace Lift96
open Polynomial
variable {n k q : ℕ}

def act (n : ℕ) (P : ℝ[X]) (t : ℝ) := P - C (t / n) * derivative P

theorem act_comm (n : ℕ) (P : ℝ[X]) (s t : ℝ) :
    act n (act n P s) t = act n (act n P t) s := by
  simp only [act,derivative_sub,derivative_C_mul]
  ring

theorem fold_perm (n : ℕ) {a b : List ℝ} (h : a.Perm b) (P : ℝ[X]) :
    List.foldl (act n) P a = List.foldl (act n) P b := by
  induction h generalizing P with
  | nil => rfl
  | cons _ _ ih => exact ih _
  | swap x y l => simp only [List.foldl_cons,act_comm n P y x]
  | trans _ _ ih1 ih2 => exact (ih1 _).trans (ih2 _)

theorem poly_fold (n : ℕ) (w : Vec k) :
    rootPoly n w = List.foldl (act n) (X ^ n) (List.ofFn w) := by
  induction k with
  | zero => simp [rootPoly]
  | succ k ih =>
    rw [rootPoly,List.ofFn_succ',List.concat_eq_append,List.foldl_append,ih]
    rfl

theorem poly_reindex (n : ℕ) (w : Vec k) (e : Fin q ≃ Fin k) :
    rootPoly n (w ∘ e) = rootPoly n w := by
  have he : q = k := by simpa using Fintype.card_congr e
  subst q
  rw [poly_fold,poly_fold]
  exact fold_perm n (Equiv.Perm.ofFn_comp_perm e w) _

theorem score_reindex (w v : Vec k) (e : Fin q ≃ Fin k) :
    score (w ∘ e) (v ∘ e) = score w v :=
  e.sum_comp (fun i => w i * v i)

theorem body_pull {u : Vec k} (h : Body n u) (e : Fin q ≃ Fin k) : Body n (u ∘ e) := by
  intro w a ha
  have eq : (w ∘ e.symm) ∘ e = w := by ext i; simp
  have hr : RootSet n (w ∘ e.symm) = RootSet n w := by
    unfold RootSet
    rw [poly_reindex]
  have hb := h (w ∘ e.symm) a (hr.symm ▸ ha)
  rw [← score_reindex _ _ e,eq] at hb
  exact hb

theorem body_reindex (n : ℕ) (u : Vec k) (e : Fin q ≃ Fin k) :
    Body n (u ∘ e) ↔ Body n u := by
  refine ⟨fun h => ?_,fun h => body_pull h e⟩
  have eq : (u ∘ e) ∘ e.symm = u := by ext i; simp
  exact eq ▸ body_pull h e.symm

end Lift96
