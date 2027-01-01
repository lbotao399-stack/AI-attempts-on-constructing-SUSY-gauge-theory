import XuGap.ActualMovingCoreConstant
import XuGap.ActualPositiveFrequencyMeasure
import XuGap.ActualProfileMeasure

noncomputable section

open MeasureTheory ENNReal

namespace XuGap

theorem actualProfileMeasure_eqPositive {τ r:ℝ} (hτ:0<τ) (hr:0<r) :
    actualProfileMeasure (fun x=>(actualPositiveWeight x).re) τ r =
      actualPositiveFrequencyMeasure (τ/r) := by
  unfold actualProfileMeasure actualPositiveFrequencyMeasure actualPositiveKernelMeasure
  have hd : (fun x:Momentum=>ENNReal.ofReal (actualPositiveWeight x).re)=
      (fun x:Momentum=>(actualPositiveDensity x:ℝ≥0∞)) := by
    funext x
    rw [←ENNReal.ofReal_coe_nnreal]
    rfl
  rw [hd]
  simp_rw [actualShellShift_rescale hr hτ]

end XuGap
