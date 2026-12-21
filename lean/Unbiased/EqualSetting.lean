import Unbiased.Gradient

noncomputable section
namespace Unbiased
open Finset
variable {I L : Type*} [Fintype I]

omit [Fintype I] in
theorem change_labels (n : ℕ) (w : I → ℝ) (e : Equiv.Perm I) (t : List I) :
    weightedTarget n (w ∘ e) t = weightedTarget n w (t.map e) := by
  induction t with
  | nil => rfl
  | cons i t ih => rw [weightedTarget,List.map_cons,weightedTarget,ih,Function.comp_apply]

theorem peak_perm (L : Type*) [Fintype L] [Nonempty L] [DecidableEq L]
    (w : I → ℝ) (e : Equiv.Perm I) : peak L (w ∘ e) = peak L w := by
  have h := peak_spec L (w ∘ e)
  have pe : ((univ : Finset I).toList.map e).Perm (univ : Finset I).toList := by
    apply (List.perm_ext_iff_of_nodup ((nodup_toList _).map e.injective) (nodup_toList _)).2
    intro i
    simp [e.surjective i]
  rw [supportPoly,change_labels,order_free _ w pe] at h
  exact h.unique (peak_spec L w)

variable [Fintype L] [Nonempty L] [DecidableEq L]

theorem Supports.perm {u : I → ℝ} (h : Supports L u) (e : Equiv.Perm I) :
    Supports L (u ∘ e) := by
  intro w
  have val := h (w ∘ e.symm)
  rw [peak_perm,← Equiv.sum_comp e] at val
  simpa only [Function.comp_apply,Equiv.symm_apply_apply] using val

namespace Measurements
variable {D : Type*} [Fintype D] [Nonempty D] [DecidableEq D] [DecidableEq I]
  (M : Measurements I L D)

theorem equal_score (h : M.Algebraic) (hk : 2 ≤ Fintype.card I)
    (n2 : 2 ≤ Fintype.card L) {u : I → ℝ} (hu : M.Exact u)
    (hit : (∑ i, u i) = peak L (fun _ : I => 1)) (x : I) :
    u x = peak L (fun _ : I => 1) / Fintype.card I := by
  obtain ⟨z,_,_,uniq,_,_⟩ := M.exposed_direction h hk n2 (w := fun _ => 1) ⟨x,one_pos⟩
  have fixed (i : I) : u i = u x := by
    let e := Equiv.swap x i
    have exact' := (M.signed_region h hk n2 _).mpr (((M.signed_region h hk n2 _).mp hu).perm e)
    have eq := (uniq _ exact' (by simpa using (Equiv.sum_comp e u).trans hit)).trans
      (uniq _ hu (by simpa using hit)).symm
    simpa [e] using congrFun eq x
  rw [sum_congr rfl (fun i _ => fixed i),sum_const,card_univ,nsmul_eq_mul] at hit
  exact (eq_div_iff (show (Fintype.card I : ℝ) ≠ 0 by exact_mod_cast (show Fintype.card I ≠ 0 by omega))).mpr
    ((mul_comm _ _).trans hit)

theorem equation17 (h : M.Algebraic) (hk : 2 ≤ Fintype.card I)
    (n2 : 2 ≤ Fintype.card L) (x : I) (b : L) :
    let w : I → ℝ := fun _ => 1
    (1 / (Fintype.card L : ℝ)^(Fintype.card I - 1)) •
      (∑ a ∈ univ.filter (fun a : Labels I L => a x = b), M.top w a) =
      channel (Fintype.card L) (peak L w / Fintype.card I) (M.effect x b) := by
  let w : I → ℝ := fun _ => 1
  let a : Labels I L := fun _ => b
  have agg := M.sharp h hk n2 w a
  dsimp only at agg
  rw [M.top_freq h hk a (j := x) (by exact one_pos)] at agg
  have eq := agg.2.1 x b
  rw [M.equal_score h hk n2 ⟨_,agg.1,agg.2.1⟩ (by simpa [w] using agg.2.2) x,
     marginal_smul,marginal_smul,smul_smul] at eq
  have sc : freq (Labels I L) * (freq L)⁻¹ =
      1 / (Fintype.card L : ℝ)^(Fintype.card I - 1) := by
    have nz : (Fintype.card L : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := L)).ne'
    have step : (Fintype.card L : ℝ) ^ Fintype.card I =
        (Fintype.card L : ℝ) ^ (Fintype.card I - 1) * (Fintype.card L : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ Fintype.card I by omega)]
    unfold freq Labels
    rw [Fintype.card_fun,Nat.cast_pow,step,inv_inv]
    field_simp
    exact mul_comm _ _
  rw [sc] at eq
  exact eq
end Measurements
end Unbiased
