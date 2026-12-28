import XuGap.ActualFrequencyCommute
noncomputable section
open scoped SchwartzMap ContDiff ENat
namespace XuGap

theorem actualFrequencyMultiplier_commute_shift (v w : Momentum) (b : ℝ → ℂ)
    (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) (f : 𝓢(Momentum,ℂ)) :
    actualFrequencyMultiplier (actualLineFrequency v) b hb hc (actualTestShift w f) =
      actualTestShift w (actualFrequencyMultiplier (actualLineFrequency v) b hb hc f) := by
  ext x
  rw [actualTestShift_apply]
  rw [show actualFrequencyMultiplier (actualLineFrequency v) b hb hc (actualTestShift w f) x =
      actualLineConvolution v ((SchwartzMap.fourierTransformCLE ℂ).symm (compactTime hb hc))
        (actualTestShift w f) x from
      congrFun (actualFrequencyMultiplier_eq_lineConvolution v b hb hc _) x,
    show actualFrequencyMultiplier (actualLineFrequency v) b hb hc f (x-w) =
      actualLineConvolution v ((SchwartzMap.fourierTransformCLE ℂ).symm (compactTime hb hc)) f (x-w) from
      congrFun (actualFrequencyMultiplier_eq_lineConvolution v b hb hc _) (x-w)]
  unfold actualLineConvolution
  simp_rw [actualTestShift_apply]
  congr 1
  funext t
  rw [show x-t • v-w=x-w-t • v by abel]

#print axioms XuGap.actualFrequencyMultiplier_commute_shift
end XuGap
