import XuGap.ActualFrequencySpatialSupport
import XuGap.MomentumMesh

noncomputable section

open scoped InnerProductSpace

namespace XuGap

def actualTimeAxis : Momentum := jointVector (coordinateAxis 0)

def actualTimeProjection : Momentum →L[ℝ] ℝ := actualLineFrequency actualTimeAxis

def actualSpaceProjection : Momentum →L[ℝ] Momentum :=
  ContinuousLinearMap.id ℝ Momentum - actualTimeProjection.smulRight actualTimeAxis

theorem actualTimeAxis_apply (j : Fin 4) : actualTimeAxis j = if j=0 then 1 else 0 := by
  cases j using Fin.cases <;> simp [actualTimeAxis,jointVector,coordinateAxis]

end XuGap
