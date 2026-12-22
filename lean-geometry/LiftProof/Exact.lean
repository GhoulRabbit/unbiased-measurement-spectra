import LiftProof.Closed
import LiftProof.ConvexChain
import LiftProof.Roots

/-! Separation and the largest-root description, without a measurement tuple. -/
noncomputable section
namespace Lift96
open Finset
variable {n k : ℕ}

def Body (n : ℕ) (u : Vec k) : Prop :=
  ∀ w : Vec k, ∀ a, IsGreatest (RootSet n w) a → score w u ≤ a

theorem rec_test [NeZero n] {u : Vec k} (h : Chain (apex n) u) : Body n u := by
  intro w a ha
  obtain ⟨v,_,hm,he⟩ := root_support (n:=n) w
  exact (he u h).trans_eq (hm.unique ha)

theorem separate {S : Set (Vec k)} (hc : Convex ℝ S) (hs : IsClosed S)
    {u : Vec k} (h : ∀ w, ∃ v ∈ S, score w u ≤ score w v) : u ∈ S := by
  by_contra h0
  obtain ⟨f,c,hl,hr⟩ := geometric_hahn_banach_closed_point hc hs h0
  let basis (i : Fin k) : Vec k := fun j => if i=j then 1 else 0
  let w : Vec k := fun i => f (basis i)
  have eq (x : Vec k) : f x = score w x := by
    have e : (∑ i, x i • basis i) = x := by
      funext i
      simp [sum_apply,basis]
    calc
      _ = f (∑ i, x i • basis i) := by rw [e]
      _ = _ := by
        rw [map_sum,score]
        exact sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]
  obtain ⟨v,hv,hv'⟩ := h w
  rw [← eq,← eq] at hv'
  exact (not_lt_of_ge hv') ((hl v hv).trans hr)

theorem body_chain [NeZero n] (u : Vec k) :
    Body n u ↔ Chain (apex n) u := by
  refine ⟨?_,rec_test⟩
  intro h
  have hc := chain_convex (apex n) k
  have hs : IsClosed {v : Vec k | Chain (apex n) v} :=
    (closed_chain n k).preimage (continuous_const.prodMk continuous_id)
  apply separate hc hs (u:=u)
  intro w
  obtain ⟨v,hv,hm,_⟩ := root_support (n:=n) w
  exact ⟨v,hv,h w _ hm⟩

theorem exact_support [NeZero n] (w : Vec k) :
    ∃ a, IsGreatest (RootSet n w) a ∧ IsGreatest (score w '' {v | Body n v}) a := by
  obtain ⟨u,hu,hm,_⟩ := root_support (n:=n) w
  refine ⟨score w u,hm,⟨u,rec_test hu,rfl⟩,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  exact (show Body n v from hv) w _ hm

end Lift96
