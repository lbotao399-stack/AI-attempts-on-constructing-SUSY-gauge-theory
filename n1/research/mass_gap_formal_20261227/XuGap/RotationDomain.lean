import XuGap.LorentzSupport
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A complete space of spatial rotations for the local lifting argument
-/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace XuGap


def properRotations : Set (Spatial →L[ℝ] Spatial) :=
  {R | (∀ p : Spatial, ‖R p‖ = ‖p‖) ∧ R.det = 1}

theorem properRotations_closed : IsClosed properRotations := by
  unfold properRotations
  rw [setOf_and, setOf_forall]
  refine IsClosed.inter (isClosed_iInter fun p => ?_)
    (isClosed_eq ContinuousLinearMap.continuous_det continuous_const)
  exact isClosed_eq (continuous_id.clm_apply continuous_const).norm continuous_const

abbrev SpaceRotation := ↥properRotations

def toSpaceRotation (R : Spatial ≃ₗᵢ[ℝ] Spatial)
    (h : R.toLinearEquiv.det = 1) : SpaceRotation :=
  ⟨R.toContinuousLinearEquiv.toContinuousLinearMap, R.norm_map, by
    change LinearMap.det (R.toLinearEquiv : Spatial →ₗ[ℝ] Spatial) = 1
    rw [← LinearEquiv.coe_det,h]
    rfl⟩

def SpaceRotation.iso (R : SpaceRotation) : Spatial ≃ₗᵢ[ℝ] Spatial :=
  let r : Spatial →ₗᵢ[ℝ] Spatial := ⟨R.val.toLinearMap,R.property.1⟩
  LinearIsometryEquiv.ofSurjective r
    ((LinearMap.injective_iff_surjective (f := r.toLinearMap)).mp r.injective)

theorem SpaceRotation.iso_det (R : SpaceRotation) : R.iso.toLinearEquiv.det = 1 := by
  apply Units.ext
  rw [LinearEquiv.coe_det]
  exact R.property.2

#print axioms XuGap.properRotations_closed
#print axioms XuGap.SpaceRotation.iso_det

end XuGap
