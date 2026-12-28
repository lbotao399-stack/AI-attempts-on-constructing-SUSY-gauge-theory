import XuGap.ActualFrequencySpatialSupport
import XuGap.MomentumSymbols
noncomputable section
open scoped InnerProductSpace
namespace XuGap

def actualTimeAxis : Momentum := jointVector (coordinateAxis 0)

def actualTimeProjection : Momentum →L[ℝ] ℝ := actualLineFrequency actualTimeAxis

def actualSpaceProjection : Momentum →L[ℝ] Momentum :=
  ContinuousLinearMap.id ℝ Momentum - actualTimeProjection.smulRight actualTimeAxis

theorem actualTimeAxis_apply (j : Fin 4) : actualTimeAxis j = if j=0 then 1 else 0 := by
  cases j using Fin.cases <;> simp [actualTimeAxis,jointVector,coordinateAxis]

theorem actualTimeProjection_apply (x : Momentum) : actualTimeProjection x=x 0 := by
  change ⟪actualTimeAxis,x⟫_ℝ = _
  rw [PiLp.inner_apply]
  simp [actualTimeAxis_apply]

theorem actualSpaceProjection_apply (x : Momentum) (j : Fin 4) :
    actualSpaceProjection x j=if j=0 then 0 else x j := by
  change (x-actualTimeProjection x • actualTimeAxis) j=_
  rw [actualTimeProjection_apply]
  simp [actualTimeAxis_apply]
  by_cases h : j=0
  · subst j; simp
  · simp [h]

theorem actualTimeProjection_axis : actualTimeProjection actualTimeAxis=1 := by
  rw [actualTimeProjection_apply,actualTimeAxis_apply]
  simp

theorem actualSpaceProjection_axis : actualSpaceProjection actualTimeAxis=0 := by
  ext j
  rw [actualSpaceProjection_apply,actualTimeAxis_apply]
  split <;> simp_all

theorem actualSpaceProjection_idem (x : Momentum) :
    actualSpaceProjection (actualSpaceProjection x)=actualSpaceProjection x := by
  ext j
  by_cases h : j=0 <;> simp [actualSpaceProjection_apply,h]

theorem actualSpaceProjection_contract (x : Momentum) : ‖actualSpaceProjection x‖ ≤ ‖x‖ := by
  have h : ‖actualSpaceProjection x‖^2 ≤ ‖x‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_le_sum
    intro j hj
    rw [actualSpaceProjection_apply]
    split
    · simp; positivity
    · rfl
  nlinarith [norm_nonneg (actualSpaceProjection x),norm_nonneg x]

theorem actualJointVector_splitPosition (x : Momentum) : jointVector (splitPosition x)=x := by
  ext j
  cases j using Fin.cases <;> rfl

#print axioms XuGap.actualJointVector_splitPosition
#print axioms XuGap.actualTimeAxis_apply
#print axioms XuGap.actualTimeProjection_apply
#print axioms XuGap.actualSpaceProjection_apply
#print axioms XuGap.actualTimeProjection_axis
#print axioms XuGap.actualSpaceProjection_axis
#print axioms XuGap.actualSpaceProjection_idem
#print axioms XuGap.actualSpaceProjection_contract
end XuGap
