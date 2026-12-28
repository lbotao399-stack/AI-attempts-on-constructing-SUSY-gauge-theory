import XuGap.ActualCylinderPartition
import XuGap.TransferKernel
noncomputable section
open Set
open scoped SchwartzMap FourierTransform ContDiff ENat
namespace XuGap

def actualFrequencyMultiplier (P : Momentum →L[ℝ] ℝ) (b : ℝ → ℂ)
    (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) : 𝓢(Momentum,ℂ) →L[ℂ] 𝓢(Momentum,ℂ) :=
  ((SchwartzMap.fourierTransformCLE ℂ).symm.toContinuousLinearMap).comp
    ((SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ)
      (actualCompactMultiplier_temperate P b hb hc)).comp
      (SchwartzMap.fourierTransformCLE ℂ).toContinuousLinearMap)

theorem actualFrequencyMultiplier_fourier (P : Momentum →L[ℝ] ℝ) (b : ℝ → ℂ)
    (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) (f : 𝓢(Momentum,ℂ)) (x : Momentum) :
    𝓕 (⇑(actualFrequencyMultiplier P b hb hc f)) x = (𝓕 ⇑f x)*b (P x) := by
  rw [← SchwartzMap.fourierTransformCLE_apply ℂ]
  change (SchwartzMap.fourierTransformCLE ℂ) ((SchwartzMap.fourierTransformCLE ℂ).symm
    ((SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ)
      (actualCompactMultiplier_temperate P b hb hc)) ((SchwartzMap.fourierTransformCLE ℂ) f))) x = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

theorem actualFrequencyMultiplier_support (P : Momentum →L[ℝ] ℝ) (b : ℝ → ℂ)
    (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) (f : 𝓢(Momentum,ℂ)) :
    Function.support (𝓕 (⇑(actualFrequencyMultiplier P b hb hc f))) ⊆
      P ⁻¹' Function.support b := by
  intro x hx
  change b (P x)≠0
  intro h
  apply hx
  rw [actualFrequencyMultiplier_fourier,h,mul_zero]

#print axioms XuGap.actualFrequencyMultiplier_fourier
#print axioms XuGap.actualFrequencyMultiplier_support
end XuGap
