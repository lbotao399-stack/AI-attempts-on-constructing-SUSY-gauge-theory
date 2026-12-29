import AnnularFit

/-!
# Quantitative closure, including bounded coefficients varying with the radius
-/
noncomputable section
open Filter Topology Set
open scoped Classical
namespace XuGap.AnnularTransfer
open NativeSchwartz

variable {I V : Type} [AddCommGroup V] [Module ℂ V]
    {P₀ : Separated I V} {s : ℕ → ℝ} {x y : ℕ → I → ℂ}

theorem to_coefficients (h : Fits P₀ s x) : Coefficients P₀ s x := by
  obtain ⟨E, fd, Y, mem, b⟩ := h
  letI : FiniteDimensional ℂ E := fd
  let e := Module.finBasis ℂ E
  refine ⟨_, fun j => (e j : V), fun n j => e.repr ⟨Y n,mem n⟩ j, ?_⟩
  have eq (n) : ∑ j, (e.repr ⟨Y n,mem n⟩ j) • (e j : V) = Y n := by
    simpa only [map_sum, map_smul, Submodule.subtype_apply] using
      congrArg E.subtype (e.sum_repr ⟨Y n,mem n⟩)
  simpa only [eq] using b

theorem fits_zero (P₀ : Separated I V) (s : ℕ → ℝ) : Fits P₀ s 0 := by
  refine ⟨⊥, inferInstance, 0, fun _ => Submodule.zero_mem _, ?_⟩
  exact fun i => ⟨0, le_rfl, Eventually.of_forall fun n => by simp⟩

theorem fits_add (a : Fits P₀ s x) (b : Fits P₀ s y) : Fits P₀ s (x + y) := by
  obtain ⟨E, de, Y, hy, c⟩ := a
  obtain ⟨F, df, Z, hz, d⟩ := b
  letI : FiniteDimensional ℂ E := de
  letI : FiniteDimensional ℂ F := df
  refine ⟨E ⊔ F, inferInstance, fun n => Y n + Z n,
    fun n => Submodule.mem_sup.mpr ⟨Y n,hy n,Z n,hz n,rfl⟩, ?_⟩
  intro i
  obtain ⟨B,hB,bx⟩ := c i
  obtain ⟨C,hC,by'⟩ := d i
  refine ⟨B+C,add_nonneg hB hC,?_⟩
  filter_upwards [bx,by'] with n h k
  rw [Pi.add_apply, Pi.add_apply, map_add, add_sub_add_comm, add_mul]
  exact (norm_add_le _ _).trans (add_le_add h k)

theorem fits_bounded (a : Fits P₀ s x) (c : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (bd : ∀ᶠ n in atTop, ‖c n‖ ≤ C) : Fits P₀ s (fun n => c n • x n) := by
  obtain ⟨E, de, Y, hy, b⟩ := a
  refine ⟨E, de, fun n => c n • Y n, fun n => E.smul_mem (c n) (hy n), ?_⟩
  intro i
  obtain ⟨B,hB,fit⟩ := b i
  refine ⟨C*B, mul_nonneg hC hB, ?_⟩
  filter_upwards [bd, fit] with n u z
  rw [Pi.smul_apply, map_smul, ← smul_sub, norm_smul, mul_assoc]
  exact mul_le_mul u z (norm_nonneg _) hC

#print axioms XuGap.AnnularTransfer.to_coefficients
#print axioms XuGap.AnnularTransfer.fits_zero
#print axioms XuGap.AnnularTransfer.fits_add
#print axioms XuGap.AnnularTransfer.fits_bounded
end XuGap.AnnularTransfer
