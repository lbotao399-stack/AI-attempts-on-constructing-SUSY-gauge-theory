import XuGap.ActualFrequencySpatialSupport
noncomputable section
open MeasureTheory Set
open scoped SchwartzMap ContDiff ENat
namespace XuGap

theorem actualFrequencyMultiplier_commute_spatial (v : Momentum) (b : ℝ → ℂ)
    (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) (g : Momentum → ℂ)
    (hg : g.HasTemperateGrowth)
    (hs : ∀ (x : Momentum) (t : ℝ), g (x-t • v)=g x) (f : 𝓢(Momentum,ℂ)) :
    actualFrequencyMultiplier (actualLineFrequency v) b hb hc
      (SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) hg f) =
    SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) hg
      (actualFrequencyMultiplier (actualLineFrequency v) b hb hc f) := by
  ext x
  change actualFrequencyMultiplier (actualLineFrequency v) b hb hc
      (SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) hg f) x =
    actualFrequencyMultiplier (actualLineFrequency v) b hb hc f x * g x
  rw [show actualFrequencyMultiplier (actualLineFrequency v) b hb hc
      (SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) hg f) x =
      actualLineConvolution v ((SchwartzMap.fourierTransformCLE ℂ).symm (compactTime hb hc))
        (SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) hg f) x from
      congrFun (actualFrequencyMultiplier_eq_lineConvolution v b hb hc _) x,
    show actualFrequencyMultiplier (actualLineFrequency v) b hb hc f x =
      actualLineConvolution v ((SchwartzMap.fourierTransformCLE ℂ).symm (compactTime hb hc)) f x from
      congrFun (actualFrequencyMultiplier_eq_lineConvolution v b hb hc _) x]
  unfold actualLineConvolution
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with t
  change _ * (f (x-t • v)*g (x-t • v)) = _
  rw [hs]
  ring

#print axioms XuGap.actualFrequencyMultiplier_commute_spatial
end XuGap
