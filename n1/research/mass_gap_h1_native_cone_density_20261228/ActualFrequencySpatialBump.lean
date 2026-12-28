import XuGap.ActualFrequencyRange
import XuGap.ActualCylinderPartition
noncomputable section
open scoped SchwartzMap
namespace XuGap
theorem actualFrequencyRange_spatialBump (r : ℝ) (hr : 0<r) (n : ℕ)
    (c : Momentum) (b : Momentum → ℂ) (hb : b.HasTemperateGrowth)
    (hbeq : b=(fun x => ↑(actualCylinderBump r hr c (actualSpaceProjection x))))
    (g : 𝓢(Momentum,ℂ)) (hg : g∈actualFrequencyRange n) :
    SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) hb g∈actualFrequencyRange n := by
  apply actualFrequencyRange_mul n b hb _ g hg
  intro x t
  have h : actualSpaceProjection (x-t • actualTimeAxis)=actualSpaceProjection x := by
    rw [map_sub,map_smul,actualSpaceProjection_axis,smul_zero,sub_zero]
  simp only [hbeq,h]
#print axioms XuGap.actualFrequencyRange_spatialBump
end XuGap
