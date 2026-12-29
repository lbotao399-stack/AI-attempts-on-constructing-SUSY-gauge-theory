import XuGap.ActualCenterRealLpDense
import XuGap.ActualCommonRNSpectralLpExtension
import XuGap.ActualCenterProjectionUnique
noncomputable section
open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace XuGap
variable {H X:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
 (T:C(X,ℂ)→⋆ₐ[ℂ](H→L[ℂ]H)) (v:H)
local notation "μ" => actualCenterScalarMeasure T v
theorem actualCenterRealLpMap_exists:
    letI:Measure.Regular μ:=by dsimp [actualCenterScalarMeasure,RealRMK.rieszMeasure];infer_instance
    ∃ L:Lp ℝ 2 μ→H,Isometry L∧∀ f:C_c(X,ℝ),L (actualCenterRealToLp μ f)=T (actualCenterRealContinuous f) v:=by
  letI:Measure.Regular μ:=by dsimp [actualCenterScalarMeasure,RealRMK.rieszMeasure];infer_instance
  apply actualDenseIsometricExtension (actualCenterRealToLp μ) (actualCenterRealToLp_denseRange μ)
  intro f g
  exact (actualCenterRealLpDist T v f g).symm
#print axioms XuGap.actualCenterRealLpMap_exists
end XuGap
