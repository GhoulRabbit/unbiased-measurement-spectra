import LiftProof.Bounds
/-! First-order information at a largest root, without simplicity assumptions.
    We compare the two support inequalities before passing to a limit. -/
noncomputable section
namespace Lift96
open Polynomial Filter
open scoped Topology

theorem pos_eventually : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin

theorem approach_zero : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

theorem at_factor {P : ℝ[X]} {a : ℝ} (ha : P.eval a = 0)
    (hp : ∀ t : ℝ, a < t → 0 < P.eval t) :
    ∃ D : ℝ[X], (∀ x, P.eval x = (x-a) * D.eval x) ∧
      (derivative P).eval a = D.eval a ∧ ∀ x, a ≤ x → 0 ≤ D.eval x := by
  obtain ⟨D,he⟩ := dvd_iff_isRoot.mpr (show IsRoot P a from ha)
  have e (x : ℝ) : P.eval x = (x-a) * D.eval x := by rw [he,eval_mul,eval_sub,eval_X,eval_C]
  have pos (x : ℝ) (hx : a < x) : 0 ≤ D.eval x := by
    have p := hp x hx
    rw [e] at p
    exact (pos_of_mul_pos_right p (sub_pos.mpr hx).le).le
  refine ⟨D,e,?_,?_⟩
  · rw [he,derivative_mul,derivative_sub,derivative_X,derivative_C]
    simp
  · intro x hx
    rcases hx.eq_or_lt with h | h
    · subst x
      have hc : Tendsto (fun y => D.eval y) (𝓝[>] a) (𝓝 (D.eval a)) :=
        tendsto_nhdsWithin_of_tendsto_nhds (D.hasDerivAt a).continuousAt
      exact ge_of_tendsto hc (mem_of_superset self_mem_nhdsWithin fun i hi => pos i hi)
    · exact pos x h

theorem slope_bounds {P R : ℝ[X]} {a u : ℝ} (ha : P.eval a = 0)
    (hp : ∀ t : ℝ, a < t → 0 < P.eval t) (hu : 0 ≤ u)
    (hplus : ∀ t : ℝ, 0 < t → ∃ x, a+t*u ≤ x ∧ x ≤ a+t ∧ P.eval x = t * R.eval x)
    (hminus : ∀ t : ℝ, 0 < t → ∃ x, a-t*u ≤ x ∧ x ≤ a ∧ P.eval x = -(t * R.eval x)) :
    u * (derivative P).eval a = R.eval a := by
  obtain ⟨D,he,hd,hn⟩ := at_factor ha hp
  rw [hd]
  apply le_antisymm
  · have h : ∀ t : ℝ, ∃ x, 0 < t → a + t*u ≤ x ∧ x ≤ a+t ∧ P.eval x = t * R.eval x := by
      intro t
      by_cases ht : 0 < t
      · obtain ⟨x,hx⟩ := hplus t ht
        exact ⟨x,fun _ => hx⟩
      · exact ⟨a,fun h => (ht h).elim⟩
    choose x hx using h
    have ht : Tendsto x (𝓝[>] (0:ℝ)) (𝓝 a) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (show Tendsto (fun t => a + t) _ (𝓝 a) by simpa using approach_zero.const_add a)
      · filter_upwards [pos_eventually] with t ht
        exact (le_add_of_nonneg_right (mul_nonneg ht.le hu)).trans (hx t ht).1
      · filter_upwards [pos_eventually] with t ht
        exact (hx t ht).2.1
    apply le_of_tendsto_of_tendsto (((D.hasDerivAt a).continuousAt.tendsto.comp ht).const_mul u)
      ((R.hasDerivAt a).continuousAt.tendsto.comp ht)
    filter_upwards [pos_eventually] with t ht
    obtain ⟨hl,_,hr⟩ := hx t ht
    change u * D.eval (x t) ≤ R.eval (x t)
    apply le_of_mul_le_mul_left _ ht
    rw [← hr,he,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hl])
      (hn _ ((le_add_of_nonneg_right (mul_nonneg ht.le hu)).trans hl))
  · have h : ∀ t : ℝ, ∃ x, 0 < t → a-t*u ≤ x ∧ x ≤ a ∧ P.eval x = -(t * R.eval x) := by
      intro t
      by_cases ht : 0 < t
      · obtain ⟨x,hx⟩ := hminus t ht
        exact ⟨x,fun _ => hx⟩
      · exact ⟨a,fun h => (ht h).elim⟩
    choose x hx using h
    have ht : Tendsto x (𝓝[>] (0:ℝ)) (𝓝 a) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (show Tendsto (fun t => a - t*u) _ (𝓝 a) by
          simpa using (approach_zero.mul_const u).const_sub a) tendsto_const_nhds
      · filter_upwards [pos_eventually] with t ht
        exact (hx t ht).1
      · filter_upwards [pos_eventually] with t ht
        exact (hx t ht).2.1
    have lim := ((D.hasDerivAt a).continuousAt.tendsto.comp ht).max
      (tendsto_const_nhds (x := (0:ℝ)))
    rw [max_eq_left (hn _ le_rfl)] at lim
    apply le_of_tendsto_of_tendsto ((R.hasDerivAt a).continuousAt.tendsto.comp ht) (lim.const_mul u)
    filter_upwards [pos_eventually] with t ht
    obtain ⟨hl,hu',hr⟩ := hx t ht
    change R.eval (x t) ≤ u * max (D.eval (x t)) 0
    apply le_of_mul_le_mul_left _ ht
    rw [← mul_assoc]
    calc
      _ = (a - x t) * D.eval (x t) := by rw [he] at hr; linarith only [hr]
      _ ≤ (a - x t) * max (D.eval (x t)) 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hu')
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hl]) (le_max_right _ _)

end Lift96
