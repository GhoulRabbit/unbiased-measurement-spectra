import LiftProof.Blocks
import LiftProof.RowDet

/-! The ordered optimizer for one stage of the real symmetric lift. -/
noncomputable section
open Matrix Finset Unbiased
namespace Lift96
variable {n : ℕ}

def Prob (d : Vec n) : Prop := Antitone d ∧ (∀ i, 0 ≤ d i) ∧ (∑ i, d i) = 1

def Density (A : Mat n) : Prop := A.PosSemidef ∧ A.trace = 1

def Permitted (X : Mat n) (d : Vec n) : Prop :=
  Density X ∧ Antitone X.diag ∧ ∃ x V, resolution X x V ∧ Dominated x d

def Stage (b : Vec n) (w : ℝ) : Mat n := diagonal b + flatMatrix (Fin n) (w / n)

def hit (X : Mat n) : ℝ := (n:ℝ)⁻¹ * ∑ i, ∑ j, X j i

theorem Permitted.prob {X : Mat n} {d : Vec n} (h : Permitted X d) :
    Prob X.diag := ⟨h.2.1,fun i => dpos (A:=X) h.1.1 i,h.1.2⟩

theorem hit_reorder (X : Mat n) (p : Equiv.Perm (Fin n)) :
    hit (reorder p X) = hit X := by
  unfold hit
  congr 1
  calc
    _ = ∑ i, ∑ j, X j (p i) := by
      exact sum_congr rfl fun i _ => Equiv.sum_comp p (fun j => X j (p i))
    _ = _ := Equiv.sum_comp p (fun i => ∑ j, X j i)

theorem hits_trace (X : Mat n) (b : Vec n) (w : ℝ) :
    (Stage b w * X).trace = (∑ i, b i * X.diag i) + w * hit X := by
  rw [Stage, Matrix.add_mul, trace_add]
  congr 1
  · simp only [Matrix.trace,diag_apply,diagonal_mul]
  · simp only [Matrix.trace,diag_apply,Matrix.mul_apply,flatMatrix,Matrix.of_apply,
      ← mul_sum,hit,div_eq_mul_inv,mul_assoc]

theorem stage_herm (b : Vec n) (w : ℝ) : (Stage b w).IsHermitian := by
  unfold IsHermitian
  ext i j
  by_cases h : i=j <;> simp [Stage,flatMatrix,diagonal_apply,h,Ne.symm]

theorem sorted_improves {b : Vec n} (hb : Antitone b)
    {X : Mat n} {p : Equiv.Perm (Fin n)} (hp : Antitone (X.diag ∘ p)) (w : ℝ) :
    (Stage b w * X).trace ≤ (Stage b w * reorder p X).trace := by
  rw [hits_trace,hits_trace,hit_reorder]
  have h := perm_maj (X.diag ∘ p) hp p.symm
  have e : (X.diag ∘ p) ∘ p.symm = X.diag := by ext; simp
  rw [e] at h
  exact add_le_add (abel h hb) le_rfl

theorem density_of_res {X U : Mat n} {d : Vec n} (hx : resolution X d U)
    (hd : Prob d) : Density X := by
  refine ⟨?_,(trace_res hx).trans hd.2.2⟩
  rw [hx.2.2]
  exact sandwich (posSemidef_diagonal_iff.mpr hd.2.1) U

theorem permitted_le {A U X : Mat n} {x d : Vec n}
    (h : resolution A x U) (hx : Permitted X d) :
    (A * X).trace ≤ ∑ i, x i * d i := by
  obtain ⟨y,V,hy,he⟩ := hx.2.2
  exact fan_le h hy he

theorem stage_opt {b d a : Vec n} (hb : Antitone b) (hd : Prob d)
    {w : ℝ} {U : Mat n} (hr : resolution (Stage b w) a U) :
    ∃ X, Permitted X d ∧ (Stage b w * X).trace = ∑ i, a i * d i := by
  let Y := U * diagonal d * Uᵀ
  obtain ⟨p,hp⟩ := perm_desc Y.diag
  have hy : resolution Y d U := ⟨hd.1,hr.2.1,rfl⟩
  have hs := hy.change p
  have hx : Permitted (reorder p Y) d :=
    ⟨density_of_res hs hd,hp,d,_,hs,Dominated.refl d⟩
  refine ⟨_,hx,le_antisymm (permitted_le hr hx) ?_⟩
  rw [← fan_eq hr d]
  exact sorted_improves hb hp w

theorem permitted_sdp {X : Mat n} {d : Vec n} (hd : Prob d) :
    Permitted X d ↔ Density X ∧ Antitone X.diag ∧
      ∀ t, 0 < t → t < n → Test X t (initial d t) := by
  constructor
  · rintro ⟨hX,hp,x,V,hr,hm⟩
    exact ⟨hX,hp,((dom_test_iff hr d).mp hm).2⟩
  rintro ⟨hX,hp,h⟩
  obtain ⟨x,V,hr⟩ := exists_res hX.1.1
  exact ⟨hX,hp,x,V,hr,(dom_test_iff hr d).mpr ⟨hX.2.trans hd.2.2.symm,h⟩⟩

end Lift96
