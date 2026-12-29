import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Prefix sums and the variational form of majorization. -/
noncomputable section
open Finset
namespace Lift96
variable {n : ℕ}
abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def initial (x : Vec n) (t : ℕ) : ℝ :=
  ∑ i, if i.val < t then x i else 0

def Dominated (x y : Vec n) : Prop :=
  (∑ i, x i) = ∑ i, y i ∧ ∀ t, initial x t ≤ initial y t

theorem initial_all (x : Vec n) {t : ℕ} (ht : n ≤ t) :
    initial x t = ∑ i, x i := by
  exact sum_congr rfl fun i _ => ite_eq_left (lt_of_lt_of_le i.isLt ht)

theorem initial_step (x : Vec (n+1)) {t : ℕ} (ht : t ≤ n) :
    initial x t = initial (fun i : Fin n => x i.castSucc) t := by
  unfold initial
  rw [Fin.sum_univ_castSucc, ite_eq_right (show ¬(Fin.last n).val < t from not_lt.mpr ht), add_zero]
  rfl

theorem truncate_le {x y : Vec (n+1)}
    (h : ∀ t, initial x t ≤ initial y t) (t : ℕ) :
    initial (fun i : Fin n => x i.castSucc) t ≤ initial (fun i : Fin n => y i.castSucc) t := by
  by_cases ht : t ≤ n
  · rw [← initial_step _ ht, ← initial_step _ ht]
    exact h t
  have hn := h n
  rw [initial_step _ le_rfl,initial_step _ le_rfl, initial_all _ le_rfl,
    initial_all _ le_rfl] at hn
  rw [initial_all _ (le_of_not_ge ht), initial_all _ (le_of_not_ge ht)]
  exact hn

theorem split_last (b x : Vec (n+1)) :
    ∑ i, b i * x i =
      (∑ i : Fin n, (b i.castSucc - b (Fin.last n)) * x i.castSucc) +
      b (Fin.last n) * ∑ i, x i := by
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc x]
  simp only [sub_mul,sum_sub_distrib,← mul_sum]
  ring

theorem abel_aux {x y b : Vec n} (h : ∀ t, initial x t ≤ initial y t)
    (hb : Antitone b) (hp : ∀ i, 0 ≤ b i) :
    ∑ i, b i * x i ≤ ∑ i, b i * y i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [split_last, split_last b y]
    have hd := h (n+1)
    rw [initial_all _ le_rfl, initial_all _ le_rfl] at hd
    refine add_le_add (ih (truncate_le h) ?_ ?_) (mul_le_mul_of_nonneg_left hd (hp _))
    · exact fun _ _ hij => sub_le_sub (hb (Fin.castSucc_le_castSucc_iff.mpr hij)) le_rfl
    · exact fun i => sub_nonneg.mpr (hb (Fin.le_last i.castSucc))

theorem abel {x y b : Vec n} (h : Dominated x y) (hb : Antitone b) :
    ∑ i, b i * x i ≤ ∑ i, b i * y i := by
  cases n with
  | zero => simp
  | succ n =>
    rw [split_last, split_last b y,h.1]
    refine add_le_add (abel_aux (truncate_le h.2) ?_ ?_) le_rfl
    · exact fun _ _ hij => sub_le_sub (hb (Fin.castSucc_le_castSucc_iff.mpr hij)) le_rfl
    · exact fun i => sub_nonneg.mpr (hb (Fin.le_last i.castSucc))


theorem Dominated.refl (v : Vec n) : Dominated v v := ⟨rfl, fun _ => le_rfl⟩

theorem Dominated.trans {x y z : Vec n} (h : Dominated x y) (k : Dominated y z) :
    Dominated x z := ⟨h.1.trans k.1,fun t => (h.2 t).trans (k.2 t)⟩

theorem cap_aux (x a : Vec n) (hx : Antitone x)
    (ha : ∀ j, 0 ≤ a j) (ha' : ∀ j, a j ≤ 1) (t : ℕ)
    (he : ∑ j, a j = ∑ j : Fin n, if j.val < t then (1:ℝ) else 0) :
    ∑ j, a j * x j ≤ initial x t := by
  let s := if h : t < n then x ⟨t,h⟩ else
    if h : 0 < n then x ⟨n-1,by omega⟩ else 0
  have left (i : Fin n) (hi : i.val < t) : s ≤ x i := by
    dsimp [s]
    split
    · exact hx (Fin.le_def.mpr hi.le)
    · rw [dite_eq_left (show 0 < n by omega)]
      exact hx (Fin.le_def.mpr (by simp; omega))
  have right (i : Fin n) (hi : ¬ i.val < t) : x i ≤ s := by
    dsimp [s]
    rw [dite_eq_left (show t < n by omega)]
    exact hx (Fin.le_def.mpr (le_of_not_gt hi))
  have h (i : Fin n) :
      a i * (x i - s) ≤ (if i.val < t then x i else 0) -
        (if i.val < t then (1:ℝ) else 0) * s := by
    split
    · next hi =>
        rw [one_mul]
        exact mul_le_of_le_one_left (sub_nonneg.mpr (left i hi)) (ha' i)
    · next hi =>
        rw [zero_mul, sub_zero]
        exact mul_nonpos_of_nonneg_of_nonpos (ha i) (sub_nonpos.mpr (right i hi))
  have k := sum_le_sum (s:=univ) fun i _ => h i
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, he,sub_le_sub_iff_right] at k
  exact k

end Lift96
