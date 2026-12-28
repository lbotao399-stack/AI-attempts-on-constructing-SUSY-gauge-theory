import XuGap.ActualLineFourier
import XuGap.ActualFrequencyMultiplier
import XuGap.TimeWindow
noncomputable section
open MeasureTheory Set
open scoped FourierTransform SchwartzMap ContDiff ENat InnerProductSpace
namespace XuGap

def actualLineFrequency (v : Momentum) : Momentum →L[ℝ] ℝ :=
  (innerSL ℝ v)

theorem actualFrequencyMultiplier_eq_lineConvolution (v : Momentum) (b : ℝ → ℂ)
    (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) (f : 𝓢(Momentum,ℂ)) :
    ⇑(actualFrequencyMultiplier (actualLineFrequency v) b hb hc f) =
      actualLineConvolution v ((SchwartzMap.fourierTransformCLE ℂ).symm (compactTime hb hc)) f := by
  let u := (SchwartzMap.fourierTransformCLE ℂ).symm (compactTime hb hc)
  let g := actualFrequencyMultiplier (actualLineFrequency v) b hb hc f
  have hu (s : ℝ) : 𝓕 ⇑u s=b s := by
    rw [← SchwartzMap.fourierTransformCLE_apply ℂ]
    change (SchwartzMap.fourierTransformCLE ℂ) ((SchwartzMap.fourierTransformCLE ℂ).symm (compactTime hb hc)) s = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have hF : 𝓕 (actualLineConvolution v u f) = 𝓕 ⇑g := by
    funext p
    rw [actualLineConvolution_fourier,hu,actualFrequencyMultiplier_fourier]
    rfl
  have hFint : Integrable (𝓕 (actualLineConvolution v u f)) := by
    rw [hF,← SchwartzMap.fourierTransformCLE_apply ℂ]
    exact SchwartzMap.integrable _
  have hinv := (actualLineConvolution_continuous v u f).fourier_inversion
    (actualLineConvolution_integrable v u f) hFint
  rw [hF] at hinv
  have hg : 𝓕⁻ (𝓕 ⇑g)=⇑g := g.continuous.fourier_inversion g.integrable (by
    rw [← SchwartzMap.fourierTransformCLE_apply ℂ]
    exact SchwartzMap.integrable _)
  exact hg ▸ hinv

theorem actualFrequencyMultiplier_spatialSupport (v : Momentum) (b : ℝ → ℂ)
    (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) (f : 𝓢(Momentum,ℂ))
    (P : Momentum →L[ℝ] Momentum) (hP : P v=0) (K : Set Momentum)
    (hf : Function.support ⇑f ⊆ P ⁻¹' K) :
    Function.support ⇑(actualFrequencyMultiplier (actualLineFrequency v) b hb hc f) ⊆ P ⁻¹' K := by
  rw [actualFrequencyMultiplier_eq_lineConvolution]
  intro x hx
  by_contra h
  apply hx
  exact actualLineConvolution_zero v _ f P hP K (fun y hy => by
    by_contra hne; exact hy (hf hne)) x h

#print axioms XuGap.actualFrequencyMultiplier_eq_lineConvolution
#print axioms XuGap.actualFrequencyMultiplier_spatialSupport
end XuGap
