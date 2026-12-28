import XuGap.ActualFiniteBandUltralimitBorelRead
noncomputable section
open Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
open CompactlySupported CompactlySupportedContinuousMap MeasureTheory

theorem actualApprox_error_tendsto (x : Hilbert U S e he) (f : FourMomentum → ℂ)
    (hf : BoundedSymbol f) :
    Tendsto (fun n => ∫ p, ‖f p-actualApprox U S e he x f hf n p‖^2
      ∂actualLimitMeasure U S e he x) atTop (𝓝 0) := by
  apply squeeze_zero (fun n => integral_nonneg fun p => sq_nonneg _)
    (actualApprox_bound U S e he x f hf) tendsto_one_div_add_atTop_nhds_zero_nat

theorem actualBorelRead_sub (f g : FourMomentum → ℂ) (hf : BoundedSymbol f) (hg : BoundedSymbol g) :
    actualBorelRead U S e he (fun p => f p-g p) (hf.diff hg) =
      actualBorelRead U S e he f hf - actualBorelRead U S e he g hg := by
  apply ContinuousLinearMap.ext
  intro x
  let μ := actualLimitMeasure U S e he x
  let F := actualApprox U S e he x f hf
  let G := actualApprox U S e he x g hg
  have hF := actualApprox_error_tendsto U S e he x f hf
  have hG := actualApprox_error_tendsto U S e he x g hg
  have ht : Tendsto (fun n => ∫ p, ‖(f p-g p)-(F n-G n) p‖^2 ∂μ) atTop (𝓝 0) := by
    have hlim := (hF.add hG).const_mul 2
    simp only [add_zero,mul_zero] at hlim
    apply squeeze_zero (fun n => integral_nonneg fun p => sq_nonneg _) _ hlim
    intro n
    have hfi := boundedSymbol_integrable_sq U S e he x _ (hf.diff (ccCplxSymbol_bounded (F n)))
    have hgi := boundedSymbol_integrable_sq U S e he x _ (hg.diff (ccCplxSymbol_bounded (G n)))
    have hfg := boundedSymbol_integrable_sq U S e he x _ ((hf.diff hg).diff (ccCplxSymbol_bounded (F n-G n)))
    change Integrable (fun p => ‖f p-F n p‖^2) μ at hfi
    change Integrable (fun p => ‖g p-G n p‖^2) μ at hgi
    change Integrable (fun p => ‖(f p-g p)-(F n-G n) p‖^2) μ at hfg
    change (∫ p, ‖(f p-g p)-(F n-G n) p‖^2 ∂μ) ≤
      2*((∫ p, ‖f p-F n p‖^2 ∂μ)+(∫ p, ‖g p-G n p‖^2 ∂μ))
    rw [← integral_add hfi hgi,← integral_const_mul]
    apply integral_mono hfg ((hfi.add hgi).const_mul 2)
    intro p
    change ‖(f p-g p)-(F n p-G n p)‖^2 ≤ 2*(‖f p-F n p‖^2+‖g p-G n p‖^2)
    have he : (f p-g p)-(F n p-G n p) = (f p-F n p)-(g p-G n p) := by ring
    rw [he]
    have h := norm_sub_le (f p-F n p) (g p-G n p)
    nlinarith [mul_self_le_mul_self (norm_nonneg _) h,sq_nonneg (‖f p-F n p‖-‖g p-G n p‖)]
  have h := actualBorelVector_unique U S e he x (fun p => f p-g p) (hf.diff hg)
    (fun n => F n-G n) ht
  have h' := (actualBorelVector_tendsto U S e he x f hf).sub
    (actualBorelVector_tendsto U S e he x g hg)
  have heq (n : ℕ) : ccCplxRead U S e he (F n-G n) x =
      ccCplxRead U S e he (F n) x - ccCplxRead U S e he (G n) x := by
    rw [ccCplxRead_sub,ContinuousLinearMap.sub_apply]
  exact tendsto_nhds_unique h (h'.congr' (Eventually.of_forall fun n => (heq n).symm))

theorem actualBorelRead_scale (f : FourMomentum → ℂ) (hf : BoundedSymbol f) (c : ℂ)
    (hcf : BoundedSymbol (fun p => c*f p)) :
    actualBorelRead U S e he (fun p => c*f p) hcf = c • actualBorelRead U S e he f hf := by
  apply ContinuousLinearMap.ext
  intro x
  let μ := actualLimitMeasure U S e he x
  let F := actualApprox U S e he x f hf
  have hF := actualApprox_error_tendsto U S e he x f hf
  have ht : Tendsto (fun n => ∫ p, ‖c*f p-(c • F n) p‖^2 ∂μ) atTop (𝓝 0) := by
    have hlim := hF.const_mul (‖c‖^2)
    simp only [mul_zero] at hlim
    apply hlim.congr'
    filter_upwards with n
    change ‖c‖^2*(∫ p, ‖f p-F n p‖^2 ∂μ) = ∫ p, ‖c*f p-(c • F n) p‖^2 ∂μ
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with p
    change ‖c‖^2*‖f p-F n p‖^2 = ‖c*f p-c*F n p‖^2
    rw [← mul_sub,norm_mul,mul_pow]
  have h := actualBorelVector_unique U S e he x (fun p => c*f p) hcf (fun n => c • F n) ht
  have h' := (actualBorelVector_tendsto U S e he x f hf).const_smul c
  have heq (n : ℕ) : ccCplxRead U S e he (c • F n) = c • ccCplxRead U S e he (F n) := by
    unfold ccCplxRead
    have hEq : ccCplxSymbol (c • F n) = fun p => c*ccCplxSymbol (F n) p := by funext p; rfl
    have hb : BoundedSymbol (fun p => c*ccCplxSymbol (F n) p) := by
      rw [← hEq]
      exact ccCplxSymbol_bounded _
    rw [readBounded_congr U S e he (ccCplxSymbol_bounded _) hb hEq]
    exact readBounded_scale U S e he (ccCplxSymbol_bounded _) c hb
  exact tendsto_nhds_unique h (h'.congr' (Eventually.of_forall fun n => by
    change c • ccCplxRead U S e he (F n) x = ccCplxRead U S e he (c • F n) x
    rw [heq,ContinuousLinearMap.smul_apply]))


end ActualUltraPreHilbert

#print axioms XuGap.ActualUltraPreHilbert.actualApprox_error_tendsto
#print axioms XuGap.ActualUltraPreHilbert.actualBorelRead_sub
#print axioms XuGap.ActualUltraPreHilbert.actualBorelRead_scale
end XuGap
