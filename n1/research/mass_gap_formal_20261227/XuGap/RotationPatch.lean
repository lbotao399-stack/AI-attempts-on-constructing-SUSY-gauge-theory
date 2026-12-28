import XuGap.RotationDomain
import XuGap.ProperTurn

/-!
# Continuous spatial cap charts based at any rotation
-/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace XuGap


theorem toSpaceRotation_apply (S : Spatial ≃ₗᵢ[ℝ] Spatial)
    (h : S.toLinearEquiv.det = 1) (p : Spatial) :
    (toSpaceRotation S h).val p = S p := rfl

def SpaceRotation.around (R : SpaceRotation) (z : ℝ × ℝ) : SpaceRotation :=
  toSpaceRotation ((capTurn z.1 z.2).symm.trans R.iso) (by
    change LinearEquiv.det ((capTurn z.1 z.2).symm.toLinearEquiv.trans R.iso.toLinearEquiv) = _
    rw [LinearEquiv.det_trans, R.iso_det, capTurn_symm_det, one_mul])

theorem SpaceRotation.around_apply (R : SpaceRotation) (z : ℝ × ℝ) (p : Spatial) :
    (R.around z).val p = R.val ((capTurn z.1 z.2).symm p) := rfl

theorem SpaceRotation.around_zero (R : SpaceRotation) : R.around 0 = R := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro p
  rw [R.around_apply]
  exact congrArg R.val (capTurn_symm_zero p)

theorem SpaceRotation.around_cont (R : SpaceRotation) : Continuous R.around := by
  apply continuous_induced_rng.mpr
  apply continuous_clm_apply.mpr
  intro p
  exact R.val.continuous.comp (capTurn_symm_cont p)

theorem SpaceRotation.turn_cont : Continuous (fun R : SpaceRotation => spatialTurn R.iso) := by
  refine continuous_pi fun p => Continuous.prodMk continuous_const ?_
  exact continuous_subtype_val.clm_apply continuous_const

#print axioms XuGap.toSpaceRotation_apply
#print axioms XuGap.SpaceRotation.around_apply
#print axioms XuGap.SpaceRotation.around_zero
#print axioms XuGap.SpaceRotation.around_cont
#print axioms XuGap.SpaceRotation.turn_cont

end XuGap
