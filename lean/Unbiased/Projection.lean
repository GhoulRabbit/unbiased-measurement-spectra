import Unbiased.SpectralOrder

/-! The explicit filter is the projection onto the entire eigenspace,
even when the largest root is multiple. -/
noncomputable section
namespace Unbiased
open Finset Polynomial
open scoped ComplexOrder

def Largest (p : ℂ[X]) (z : ℝ) : Prop :=
  p.IsRoot (z:ℂ) ∧ ∀ y : ℝ, p.IsRoot (y:ℂ) → y ≤ z

theorem Largest.unique {p : ℂ[X]} {z y : ℝ} (h : Largest p z)
    (g : Largest p y) : z = y := le_antisymm (g.2 _ h.1) (h.2 _ g.1)

theorem power_root_iff {p : ℂ[X]} {r : ℕ} (hr : r ≠ 0) (z : ℝ) :
    (p^r).IsRoot (z:ℂ) ↔ p.IsRoot (z:ℂ) := by
  rw [Polynomial.IsRoot.def,Polynomial.IsRoot.def,eval_pow,pow_eq_zero_iff hr]

variable {D : Type*} [DecidableEq D] [Fintype D] {A : Mat D}

theorem has_largest [Nonempty D] (h : A.IsHermitian) :
    ∃ z, Largest A.charpoly z := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ h.eigenvalues univ_nonempty
  refine ⟨h.eigenvalues i,(root_iff h _).mpr ⟨i,rfl⟩,?_⟩
  intro y hy
  obtain ⟨j,rfl⟩ := (root_iff h y).mp hy
  exact hi j (mem_univ j)

structure TopProjection (A : Mat D) (z : ℝ) (Z : Mat D) : Prop where
  positive : Z.PosSemidef
  proj : Z * Z = Z
  nonzero : Z ≠ 0
  eigen : A * Z = z • Z
  whole : ∀ V : Mat D, A * V = z • V → Z * V = V
  upper : (z • (1:Mat D) - A).PosSemidef

theorem isolate_top (h : A.IsHermitian) {z : ℝ} (hz : Largest A.charpoly z)
    (t : List ℝ) (out : z ∉ t) (rest : ∀ y : ℝ, A.charpoly.IsRoot (y:ℂ) → y ≠ z → y ∈ t) :
    TopProjection A z (isolate A z t) := by
  let Z := isolate A z t
  have eigen : A * Z = z • Z := by
    apply by_columns h
    intro j
    rw [mul_assoc,smul_mul_assoc]
    by_cases e0 : h.eigenvalues j = z
    · have he := eigen_col h j
      rw [e0] at he
      rw [show Z * col h.eigenvectorUnitary j = col h.eigenvectorUnitary j from
        isolate_preserves he t out,he]
    · have he : Z * col h.eigenvectorUnitary j = 0 := isolate_kills (eigen_col h j) z t
        (rest _ ((root_iff h _).mpr ⟨j,rfl⟩) e0)
      rw [he,mul_zero,smul_zero]
  have id : Z * Z = Z := isolate_preserves eigen t out
  have self : star Z = Z := isolate_star h.eq _ _
  refine ⟨?_,id,?_,eigen,fun _ he => isolate_preserves he t out,
    spec_upper h z (fun j => hz.2 _ ((root_iff h _).mpr ⟨j,rfl⟩))⟩
  · change Z.PosSemidef
    rw [← show star Z * Z = Z by rw [self,id]]
    exact Matrix.posSemidef_conjTranspose_mul_self Z
  · obtain ⟨i,hi⟩ := (root_iff h _).mp hz.1
    have he := eigen_col h i
    rw [hi] at he
    have ht := isolate_preserves he t out
    intro hz0
    rw [hz0,zero_mul] at ht
    exact col_nonzero (Unitary.coe_star_mul_self h.eigenvectorUnitary) i ht.symm

theorem TopProjection.unique {z : ℝ} {Z T : Mat D} (h : TopProjection A z Z)
    (g : TopProjection A z T) : Z = T := by
  have hs : star Z = Z := h.positive.isHermitian.eq
  have ht : star T = T := g.positive.isHermitian.eq
  have he := congrArg star (g.whole Z h.eigen)
  rwa [star_mul,hs,ht,h.whole T g.eigen,eq_comm] at he

end Unbiased
