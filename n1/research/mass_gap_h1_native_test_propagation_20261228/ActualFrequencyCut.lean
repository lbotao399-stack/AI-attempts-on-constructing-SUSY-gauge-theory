import XuGap.ActualProjectionCut
import XuGap.ActualFrequencyMultiplier
noncomputable section
open Filter Topology
open scoped SchwartzMap FourierTransform ContDiff ENat
namespace XuGap

def actualScalarProjectionBump (P : Momentum →L[ℝ] ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  ↑((actualUnitBump : ContDiffBump (0:ℝ)) ((((n:ℝ)+1)*(1+‖P‖))⁻¹ • t))

theorem actualScalarProjectionBump_smooth (P : Momentum →L[ℝ] ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (actualScalarProjectionBump P n) :=
  (Complex.ofRealCLM.contDiff.comp (actualUnitBump.contDiff (n:=⊤))).comp
    (contDiff_const.smul contDiff_id)

theorem actualScalarProjectionBump_compact (P : Momentum →L[ℝ] ℝ) (n : ℕ) :
    HasCompactSupport (actualScalarProjectionBump P n) :=
  ((actualUnitBump : ContDiffBump (0:ℝ)).hasCompactSupport.comp_left
      (g:=Complex.ofReal) (by simp)).comp_smul (by positivity)

def actualFrequencyCut (P : Momentum →L[ℝ] ℝ) (n : ℕ) :=
  actualFrequencyMultiplier P (actualScalarProjectionBump P n)
    (actualScalarProjectionBump_smooth P n) (actualScalarProjectionBump_compact P n)

theorem actualFrequencyCut_tendsto (P : Momentum →L[ℝ] ℝ) (f : 𝓢(Momentum,ℂ)) :
    Tendsto (fun n => actualFrequencyCut P n f) atTop (𝓝 f) := by
  let F : 𝓢(Momentum,ℂ) ≃L[ℂ] 𝓢(Momentum,ℂ) := SchwartzMap.fourierTransformCLE ℂ
  have h := (F.symm.continuous.tendsto (F f)).comp (actualProjectionCut_tendsto P (F f))
  have heq (n : ℕ) : actualFrequencyCut P n f =
      (SchwartzMap.fourierTransformCLE ℂ).symm
        (actualProjectionCut P n ((SchwartzMap.fourierTransformCLE ℂ) f)) := by
    unfold actualFrequencyCut actualFrequencyMultiplier
    change (SchwartzMap.fourierTransformCLE ℂ).symm _ =
      (SchwartzMap.fourierTransformCLE ℂ).symm _
    congr 1
  simp_rw [heq]
  simpa [F,Function.comp_apply] using h

#print axioms XuGap.actualScalarProjectionBump_smooth
#print axioms XuGap.actualScalarProjectionBump_compact
#print axioms XuGap.actualFrequencyCut_tendsto
end XuGap
