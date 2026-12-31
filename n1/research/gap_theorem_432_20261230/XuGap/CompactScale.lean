import XuGap.ContinuumDomain
import XuGap.FifthPower
import XuGap.LorentzSupport

/-!
# Compact spacetime tests for the lift

The scaled test in physical coordinates has the Jacobian E⁴ and the
field multiplier E⁻⁵. The spatial support, the initial time support
and the time shift each consume at most a quarter of the cone radius.
-/

noncomputable section

open MeasureTheory Filter Topology Set

open scoped SchwartzMap ContDiff ENat

namespace XuGap

def spatialPart : Momentum →L[ℝ] Spatial :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (splitPosition x).2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def timePart : Momentum →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => x 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem split_norm (x : Momentum) : ‖x‖ ≤ ‖timePart x‖ + ‖spatialPart x‖ := by
  have h : ‖x‖^2 = ‖timePart x‖^2 + ‖spatialPart x‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_succ,PiLp.norm_sq_eq_of_L2]
    rfl
  nlinarith [norm_nonneg x,norm_nonneg (timePart x),norm_nonneg (spatialPart x),
    mul_nonneg (norm_nonneg (timePart x)) (norm_nonneg (spatialPart x))]

def localCone (r : ℝ) : Set Momentum := {x | ‖timePart x‖ + ‖spatialPart x‖ ≤ r}

theorem localCone_closed (r : ℝ) : IsClosed (localCone r) :=
  isClosed_le (timePart.continuous.norm.add spatialPart.continuous.norm) continuous_const

end XuGap
