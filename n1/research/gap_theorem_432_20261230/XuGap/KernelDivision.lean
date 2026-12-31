import XuGap.BoostPatch

/-!
# Actual Fourier division on a transfer patch

Differentiate the inverse kernel, then integrate by parts on
the bounded translated operator. This fixes the complex phase
and also applies to singular transfer spectra.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {g d : 𝓢(Momentum, ℂ)} {v : Momentum} {τ : ℝ}

theorem inverse_direction (h : ∀ k, d k * (⟪k,v⟫_ℝ : ℂ) = g k) :
    LineDeriv.lineDerivOpCLM ℂ 𝓢(Momentum, ℂ) v (inverseKernel d) =
      (2 * (π:ℂ) * Complex.I) • inverseKernel g := by
  apply (FourierTransform.fourierCLE ℂ 𝓢(Momentum, ℂ)).injective
  rw [map_smul]
  apply SchwartzMap.ext
  intro k
  have hi : Integrable (fderiv ℝ (⇑(inverseKernel d))) := by
    simpa only [show (⇑(SchwartzMap.fderivCLM ℂ Momentum ℂ (inverseKernel d))) =
      fderiv ℝ (⇑(inverseKernel d)) from funext (SchwartzMap.fderivCLM_apply ℂ _)] using
      (SchwartzMap.fderivCLM ℂ Momentum ℂ (inverseKernel d)).integrable (μ := volume)
  have hD : Differentiable ℝ (⇑(inverseKernel d)) := fun _ => (inverseKernel d).differentiableAt
  have e : ⇑(LineDeriv.lineDerivOpCLM ℂ 𝓢(Momentum, ℂ) v (inverseKernel d)) =
      fun x => fderiv ℝ (⇑(inverseKernel d)) x v :=
    funext (SchwartzMap.lineDerivOp_apply_eq_fderiv v _)
  have he : 𝓕 (⇑(inverseKernel d)) k =
      (FourierTransform.fourierCLE ℂ 𝓢(Momentum, ℂ)) (inverseKernel d) k := rfl
  change 𝓕 (⇑(LineDeriv.lineDerivOpCLM ℂ 𝓢(Momentum, ℂ) v (inverseKernel d))) k = _
  rw [e,
    ← Real.fourier_continuousLinearMap_apply hi,
    Real.fourier_fderiv (inverseKernel d).integrable hD hi,
    VectorFourier.fourierSMulRight_apply,neg_apply,
    neg_apply,innerSL_apply_apply,he,smul_apply,
    inverseKernel, inverseKernel,ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply, Complex.real_smul,Complex.ofReal_neg,
    smul_eq_mul,smul_eq_mul,← h]
  ring

theorem shellShift_apply (τ : ℝ) (x : Momentum) :
    shellShift τ x = (-(2*π)*τ⁻¹) • x := by
  unfold shellShift translateBy
  rw [map_smulₛₗ,starRingEnd_apply,star_trivial,ContinuousLinearMap.adjoint_id,
    smul_apply,ContinuousLinearMap.id_apply,smul_smul]

theorem patch_divide (χ : CompactTransfer) (v : Momentum)
    (hn : ∀ k ∈ tsupport χ.f, ⟪k,v⟫_ℝ ≠ 0) :
    ∃ d : 𝓢(Momentum, ℂ), (∀ k, d k * (⟪k,v⟫_ℝ : ℂ) = χ.test k) ∧
      (∀ k, d k ≠ 0 → χ.test k ≠ 0) := by
  let m : Momentum →L[ℝ] ℝ := innerSL ℝ v
  have hm (k : Momentum) : m k = ⟪k,v⟫_ℝ := real_inner_comm k v
  have hd (k : Momentum) (hk : k ∈ tsupport χ.f) : m k ≠ 0 := by
    rw [hm]
    exact hn _ hk
  refine ⟨compactSchwartz (patch_reciprocal χ.smooth m hd) χ.compact.mul_right,?_,?_⟩
  · intro k
    change χ.f k * (m k : ℂ)⁻¹ * _ = χ.f k
    rw [← hm]
    by_cases h : χ.f k = 0
    · rw [h,zero_mul,zero_mul]
    have hx : (m k : ℂ) ≠ 0 := by exact_mod_cast hd k (subset_closure h)
    exact inv_mul_cancel_right₀ hx _
  · intro k h
    change χ.f k * (m k : ℂ)⁻¹ ≠ 0 at h
    exact left_ne_zero_of_mul h

end XuGap
