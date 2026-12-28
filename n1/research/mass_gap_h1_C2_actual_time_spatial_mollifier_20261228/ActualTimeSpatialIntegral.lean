import XuGap.ActualTimeSpatialMeasure
import XuGap.RestSpace
import XuGap.AxisMotion
noncomputable section
open MeasureTheory Set Topology
namespace XuGap
def actualTimeSpatialEquiv : Momentum ≃ᵐ FourMomentum where
  toFun:=splitPosition
  invFun:=jointVector
  left_inv x:=by ext j; cases j using Fin.cases <;> rfl
  right_inv p:=Prod.ext (by rfl) (by ext j;rfl)
  measurable_toFun:=splitPosition_continuous.measurable
  measurable_invFun:=jointVector.continuous.measurable
theorem actualJointVector_time_space (t:ℝ) (y:Spatial):
    jointVector (t,y)=t • axis 0+spaceVector y:=by
  ext j
  cases j using Fin.cases
  · change t=t*1+0
    ring
  · rename_i j
    change y j=t*0+y j
    ring
theorem actualTimeSpatial_integral {Y:Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (G:Momentum→Y) (hG:Integrable G):
    (∫ x,G x) = ∫ t:ℝ,∫ y:Spatial,G (t • axis 0+spaceVector y):=by
  have hp:MeasurePreserving actualTimeSpatialEquiv (volume:Measure Momentum)
      ((volume:Measure ℝ).prod (volume:Measure Spatial)):=actualSplitPosition_measurePreserving
  have hi:MeasurePreserving actualTimeSpatialEquiv.symm ((volume:Measure ℝ).prod (volume:Measure Spatial))
      (volume:Measure Momentum):=hp.symm
  have hG':Integrable (fun p:FourMomentum=>G (actualTimeSpatialEquiv.symm p))
      ((volume:Measure ℝ).prod (volume:Measure Spatial)):=
    (hi.integrable_comp_emb actualTimeSpatialEquiv.symm.measurableEmbedding).mpr hG
  rw [←hi.integral_comp' G,integral_prod _ hG']
  congr 1
  funext t
  congr 1
  funext y
  change G (jointVector (t,y))=_
  rw [actualJointVector_time_space]
theorem actualTimeSpatial_integral_spatialFirst {Y:Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (G:Momentum→Y) (hG:Integrable G):
    (∫ x,G x) = ∫ y:Spatial,∫ t:ℝ,G (t • axis 0+spaceVector y):=by
  have hp:MeasurePreserving actualTimeSpatialEquiv (volume:Measure Momentum)
      ((volume:Measure ℝ).prod (volume:Measure Spatial)):=actualSplitPosition_measurePreserving
  have hi:MeasurePreserving actualTimeSpatialEquiv.symm ((volume:Measure ℝ).prod (volume:Measure Spatial))
      (volume:Measure Momentum):=hp.symm
  have hG':Integrable (fun p:FourMomentum=>G (actualTimeSpatialEquiv.symm p))
      ((volume:Measure ℝ).prod (volume:Measure Spatial)):=
    (hi.integrable_comp_emb actualTimeSpatialEquiv.symm.measurableEmbedding).mpr hG
  rw [←hi.integral_comp' G,integral_prod_symm _ hG']
  congr 1
  funext y
  congr 1
  funext t
  change G (jointVector (t,y))=_
  rw [actualJointVector_time_space]
#print axioms XuGap.actualTimeSpatial_integral_spatialFirst
#print axioms XuGap.actualJointVector_time_space
#print axioms XuGap.actualTimeSpatial_integral
end XuGap
