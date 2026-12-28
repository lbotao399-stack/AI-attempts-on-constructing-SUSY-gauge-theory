import XuGap.ActualFiniteBandUltralimitBorelContinuous
import XuGap.ActualFiniteBandUltralimitBorelAlgebra

/-! Actual finite-band spectral bridge; no componentwise Borel
identification at discontinuities is assumed. -/
noncomputable section
open Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
open CompactlySupported CompactlySupportedContinuousMap MeasureTheory

theorem actualBorelRead_measure_re (x : Hilbert U S e he) (f : FourMomentum → ℂ)
    (hf : BoundedSymbol f) (hp : ∀ n, 0 < e n) :
    (⟪x,actualBorelRead U S e he f hf x⟫_ℂ).re =
      (∫ p, f p ∂actualLimitMeasure U S e he x).re := by
  let μ := actualLimitMeasure U S e he x
  letI := actualLimitMeasure_finite U S e he x
  have h1 : BoundedSymbol (fun _ : FourMomentum => (1:ℂ)) := ⟨measurable_const,1,by simp⟩
  have hread1 : actualBorelRead U S e he (fun _ => 1) h1 = 1 := by
    rw [← actualFullRead_bounded U S e he _ h1,actualFullRead_one U S e he hp]
  have hmass : μ univ = ENNReal.ofReal (‖x‖^2) :=
    le_antisymm (actualLimitMeasure_mass_le U S e he x) (actualLimitMeasure_mass_lower U S e he x hp)
  have hm : (∫ _ : FourMomentum, (1:ℝ) ∂μ) = ‖x‖^2 := by
    simp [integral_const,measureReal_def,smul_eq_mul,hmass,ENNReal.toReal_ofReal (sq_nonneg _)]
  have hfin : Integrable f μ := by
    obtain ⟨hmf,C,hCf⟩ := hf
    have hmem : MemLp f 1 μ := MemLp.of_bound hmf.aestronglyMeasurable C (Eventually.of_forall hCf)
    exact memLp_one_iff_integrable.mp hmem
  have hsq := actualBorelRead_square U S e he (fun p => (1:ℂ)-f p) (h1.diff hf) x
  rw [actualBorelRead_sub U S e he _ _ h1 hf,hread1,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply,norm_sub_sq (𝕜 := ℂ)] at hsq
  rw [actualBorelRead_square U S e he f hf x] at hsq
  have hnorm (p : FourMomentum) : ‖(1:ℂ)-f p‖^2 = 1-2*(f p).re+‖f p‖^2 := by
    rw [norm_sub_sq (𝕜 := ℂ)]
    simp
  have hi : (∫ p, ‖(1:ℂ)-f p‖^2 ∂μ) =
      ‖x‖^2-2*(∫ p,f p ∂μ).re+∫ p,‖f p‖^2 ∂μ := by
    simp_rw [hnorm]
    have hr : Integrable (fun p => (f p).re) μ := hfin.re
    have hi1 : Integrable (fun _ : FourMomentum => (1:ℝ)) μ := integrable_const _
    change (∫ p, ((fun _ : FourMomentum => (1:ℝ))-(fun p => 2*(f p).re)) p+‖f p‖^2 ∂μ) = _
    rw [integral_add (hi1.sub (hr.const_mul 2)) (boundedSymbol_integrable_sq U S e he x f hf)]
    simp only [Pi.sub_apply]
    rw [integral_sub hi1 (hr.const_mul 2),integral_const_mul,hm]
    have h := integral_re hfin
    exact congrArg (fun r => ‖x‖^2-2*r+∫ p,‖f p‖^2 ∂μ) h
  change _ = ∫ p, ‖(1:ℂ)-f p‖^2 ∂μ at hsq
  rw [hi] at hsq
  change _ = _
  change ‖x‖^2-2*(⟪x,actualBorelRead U S e he f hf x⟫_ℂ).re+
      (∫ p, ‖f p‖^2 ∂μ) = _ at hsq
  linarith

theorem actualBorelRead_measure (x : Hilbert U S e he) (f : FourMomentum → ℂ)
    (hf : BoundedSymbol f) (hp : ∀ n, 0 < e n) :
    ⟪x,actualBorelRead U S e he f hf x⟫_ℂ =
      ∫ p, f p ∂actualLimitMeasure U S e he x := by
  apply Complex.ext
  · exact actualBorelRead_measure_re U S e he x f hf hp
  · have hb : BoundedSymbol (fun p => Complex.I*f p) := by
      obtain ⟨hm,C,hC⟩ := hf
      refine ⟨measurable_const.mul hm,C,fun p => ?_⟩
      simpa using hC p
    have h := actualBorelRead_measure_re U S e he x _ hb hp
    rw [actualBorelRead_scale U S e he f hf Complex.I hb,ContinuousLinearMap.smul_apply,
      inner_smul_right,integral_const_mul] at h
    simp [Complex.mul_re] at h
    linarith


end ActualUltraPreHilbert

#print axioms XuGap.ActualUltraPreHilbert.actualBorelRead_measure_re
#print axioms XuGap.ActualUltraPreHilbert.actualBorelRead_measure
end XuGap
