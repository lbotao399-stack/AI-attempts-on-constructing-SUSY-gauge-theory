import ChargeLimit.PlaquetteInterlace
import ChargeLimit.SkewDecompose

/-! Any complex alternating matrix on at most twelve output indices
is a chiral congruence. The cutoff Gram matrix enters only through
its proven finite-volume invertibility. -/
noncomputable section
open Paper Matrix MeasureTheory Filter
open scoped Topology
namespace ChargeLimit.Plaquette
open Haar Contact ChargeLimit.Finite
variable {N : ℕ+} {c : SU2 → ℝ}


variable {ι : Type} [Fintype ι]

lemma overlapBlock_unit (N : ℕ+) (β : ℝ) (hc : IsCutoff c) :
    IsUnit (overlapBlock N β c).det := by
  rw [overlapBlock,← RingHom.map_det,isUnit_iff_ne_zero]
  exact Complex.ofReal_ne_zero.mpr (block_positive N β hc).det_pos.ne'

lemma two_matrices {A : Matrix ι ι ℂ} (ha : Aᵀ = -A) (hi : Fintype.card ι ≤ 12) :
    ∃ U V : Matrix ι Face ℂ, A = U * Vᵀ - (U * Vᵀ)ᵀ := by
  have hn : Fintype.card ι ≤ 2*Fintype.card Face := by rw [Haar.six]; exact hi
  obtain ⟨u,v,h⟩ := Skew.decompose ha hn
  refine ⟨Matrix.of fun i p => u p i,Matrix.of fun i p => v p i,?_⟩
  ext i j : 1
  rw [h,Matrix.sub_apply,transpose_apply,Matrix.mul_apply,Matrix.mul_apply,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Skew.wedge,Matrix.of_apply,transpose_apply]
  ring

theorem synthesize (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (s : Bool)
    {A : Matrix ι ι ℂ} (ha : Aᵀ = -A) (hi : Fintype.card ι ≤ 12) :
    ∃ T : Matrix ι Mode ℂ, transported N β c s T = A := by
  obtain ⟨U,V,h⟩ := two_matrices ha hi
  refine ⟨interlace s (U * (overlapBlock N β c)⁻¹) V,?_⟩
  rw [interlace_form,Matrix.nonsing_inv_mul_cancel_right _ _ (overlapBlock_unit N β hc)]
  exact h.symm

theorem synthesize_scaled (N : ℕ+) {a : ℝ} (ha : a ≠ 0) (β : ℝ)
    (hc : IsCutoff c) (s : Bool) {A : Matrix ι ι ℂ} (halt : Aᵀ = -A)
    (hi : Fintype.card ι ≤ 12) :
    ∃ T : Matrix ι Mode ℂ, (a:ℂ)^4 • transported N β c s T = A := by
  have h : (((a:ℂ)^4)⁻¹ • A)ᵀ = -(((a:ℂ)^4)⁻¹ • A) := by
    rw [Matrix.transpose_smul,halt,smul_neg]
  obtain ⟨T,ht⟩ := synthesize N β hc s h hi
  exact ⟨T,by rw [ht,smul_inv_smul₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ha))]⟩

end ChargeLimit.Plaquette
