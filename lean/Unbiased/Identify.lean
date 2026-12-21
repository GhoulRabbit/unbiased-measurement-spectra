import Unbiased.Flat

/-! Finite interpolation extracts multiplicities directly from the
ordinary power sums of two finite real lists. -/
noncomputable section
namespace Unbiased
open Finset Polynomial

variable {D L : Type*} [Fintype D] [Fintype L]

def testProd (u : D → ℝ) (B : Finset ℝ) (m : ℕ) : ℝ :=
  ∑ i, u i ^ m * ∏ a ∈ B, (u i - a)

theorem test_insert (u : D → ℝ) (B : Finset ℝ) (a : ℝ) (ha : a ∉ B) (m : ℕ) :
    testProd u (insert a B) m = testProd u B (m+1) - a * testProd u B m := by
  rw [testProd,testProd,testProd,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [prod_insert ha,pow_succ]
  ring

theorem test_ind (u : D → ℝ) (v : L → ℝ) (r : ℕ)
    (hs : ∀ m : ℕ, (∑ i, u i ^ m) = (r:ℝ) * ∑ j, v j ^ m)
    (B : Finset ℝ) (m : ℕ) :
    testProd u B m = r * testProd v B m := by
  induction B using Finset.induction_on generalizing m with
  | empty => simpa [testProd] using hs m
  | @insert a B ha ih =>
    rw [test_insert _ _ _ ha,test_insert _ _ _ ha,ih,ih]
    ring

theorem test_fiber (u : D → ℝ) (B : Finset ℝ) (hu : ∀ i ∈ univ, u i ∈ B) (a : ℝ) :
    testProd u (B.erase a) 0 =
      ((univ.filter (fun i => u i = a)).card:ℝ) * ∏ t ∈ B.erase a, (a-t) := by
  simp only [testProd,pow_zero,one_mul]
  rw [← nsmul_eq_mul,← sum_const,sum_filter]
  refine sum_congr rfl fun i hi => ?_
  split
  · rename_i h; rw [h]
  · rename_i h
    exact prod_eq_zero (mem_erase.mpr ⟨h,hu i hi⟩) (sub_self _)

theorem match_fiber (u : D → ℝ) (v : L → ℝ) (r : ℕ)
    (hs : ∀ m : ℕ, (∑ i, u i ^ m) = (r:ℝ) * ∑ j, v j ^ m)
    (B : Finset ℝ) (hu : ∀ i ∈ univ, u i ∈ B) (hv : ∀ j ∈ univ, v j ∈ B) (a : ℝ) :
    (univ.filter (fun i => u i = a)).card = r * (univ.filter (fun j => v j = a)).card := by
  have e0 := test_ind u v r hs (B.erase a) 0
  rw [test_fiber _ B hu,test_fiber _ B hv,← mul_assoc] at e0
  have hne : (∏ t ∈ B.erase a, (a-t)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ ht => sub_ne_zero.mpr (mem_erase.mp ht).1.symm
  exact_mod_cast mul_right_cancel₀ hne e0

variable [DecidableEq D] [DecidableEq L]

theorem match_char (u : D → ℝ) (v : L → ℝ) (r : ℕ)
    (hs : ∀ m : ℕ, (∑ i, u i ^ m) = (r:ℝ) * ∑ j, v j ^ m) :
    (asDiag u).charpoly = (asDiag v).charpoly ^ r := by
  let B := univ.image u ∪ univ.image v
  have hu : ∀ i ∈ univ, u i ∈ B := fun i h => mem_union_left _ (mem_image_of_mem _ h)
  have hv : ∀ j ∈ univ, v j ∈ B := fun j h => mem_union_right _ (mem_image_of_mem _ h)
  let f (a : ℝ) : ℂ[X] := X - C (a:ℂ)
  rw [asDiag,diag_polynomial,asDiag,diag_polynomial]
  change (∏ i, f (u i)) = (∏ j, f (v j)) ^ r
  rw [← prod_fiberwise_of_maps_to' hu f,← prod_fiberwise_of_maps_to' hv f,← prod_pow]
  refine prod_congr rfl fun a _ => ?_
  rw [prod_const,prod_const,match_fiber u v r hs B hu hv a,Nat.mul_comm,pow_mul]

end Unbiased
