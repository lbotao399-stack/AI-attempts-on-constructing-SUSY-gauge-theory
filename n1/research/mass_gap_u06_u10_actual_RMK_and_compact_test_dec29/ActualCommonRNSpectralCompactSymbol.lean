import XuGap.ActualCommonRNPrimitiveActualClosureCstar
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
noncomputable section
set_option maxHeartbeats 900000
open Set MeasureTheory Topology
open scoped CompactlySupported InnerProductSpace
namespace XuGap
/-- Compactly supported real symbol, embedded in the actual original
complex spectral calculus. -/
def actualCompactRealSymbol (f:C_c(FourMomentum,ℝ)) :FourMomentum→ℂ:=fun p=>f p

theorem actualCompactRealSymbol_bounded (f:C_c(FourMomentum,ℝ)):
    BoundedSymbol (actualCompactRealSymbol f):=by
  refine ⟨Complex.continuous_ofReal.measurable.comp f.continuous.measurable,?_⟩
  obtain ⟨C,hC⟩:=f.hasCompactSupport.exists_bound_of_continuousOn f.continuous.continuousOn
  refine ⟨max C 0,fun p=>?_⟩
  rw [actualCompactRealSymbol,Complex.norm_real]
  by_cases hp:p∈tsupport f
  · exact (hC p hp).trans (le_max_left _ _)
  · rw [image_eq_zero_of_nmem_tsupport hp,norm_zero]
    exact le_max_right _ _

def actualCompactRealSqrt (f:C_c(FourMomentum,ℝ)):C_c(FourMomentum,ℝ):=
  { toContinuousMap:=⟨fun p=>Real.sqrt (f p),Real.continuous_sqrt.comp f.continuous⟩
    hasCompactSupport' := by
      change HasCompactSupport (Real.sqrt ∘ (f:FourMomentum→ℝ))
      exact f.hasCompactSupport.comp_left Real.sqrt_zero }

theorem actualCompactRealSqrt_sq (f:C_c(FourMomentum,ℝ)) (hf:0≤f):
    actualCompactRealSqrt f*actualCompactRealSqrt f=f:=by
  ext p
  change Real.sqrt (f p)*Real.sqrt (f p)=f p
  exact Real.mul_self_sqrt (hf p)

#print axioms XuGap.actualCompactRealSymbol_bounded
#print axioms XuGap.actualCompactRealSqrt_sq
end XuGap
