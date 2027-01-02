import WilsonMoment.Coordinates

/-! Translate the Haar integral through a unit quaternion rotating one of the three real transverse axes. The integral of the translated weight is independent of the rotation angle. -/
namespace XuGap.WilsonMoment
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 (chord chord_sq physicalUnitNorm)
open ActualNativeQuaternionChord851 (relativeTraceDot)
open ActualRepairCompactAngle851 (unitQuat unitQuat_fund quat)
open BlockNoise (weight normalizer weight_cont)
open MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator
variable (t : ℝ)
variable (j : Fin 3) (θ : ℝ)

def rotated (u : SU2) := Real.cos θ * axis u + Real.sin θ * projection u j

theorem plane : ∃ q : SU2, ∀ u, axis (u*q⁻¹) = rotated j θ u := by
  have a := Real.sin_sq_add_cos_sq θ
  fin_cases j
  · refine ⟨unitQuat (Real.cos θ) (Real.sin θ) 0 0 (by linarith), fun u => ?_⟩
    rw [axis,relativeTraceDot,unitQuat_fund]
    simp [rotated,axis,projection,quat,-Complex.ofReal_cos,-Complex.ofReal_sin]
    ring
  · refine ⟨unitQuat (Real.cos θ) 0 (Real.sin θ) 0 (by linarith), fun u => ?_⟩
    rw [axis,relativeTraceDot,unitQuat_fund]
    simp [rotated,axis,projection,quat,-Complex.ofReal_cos,-Complex.ofReal_sin]
    ring
  refine ⟨unitQuat (Real.cos θ) 0 0 (Real.sin θ) (by linarith), fun u => ?_⟩
  rw [axis,relativeTraceDot,unitQuat_fund]
  simp [rotated,axis,projection,quat,-Complex.ofReal_cos,-Complex.ofReal_sin]
  ring

def tilted (u : SU2) := Real.exp (t * (rotated j θ u - 1))

theorem invariant :
    (∫ u, tilted t j θ u ∂gaugeHaar) = normalizer t 1 := by
  obtain ⟨q,h⟩ := plane j θ
  haveI := TreePaths.right
  have e : tilted t j θ = fun u => weight t 1 (u*q⁻¹) := by
    funext u
    rw [tilted,density,h]
  rw [e,integral_mul_right_eq_self (weight t 1) q⁻¹,normalizer]

end
end XuGap.WilsonMoment
#print axioms XuGap.WilsonMoment.rotated
#print axioms XuGap.WilsonMoment.plane
#print axioms XuGap.WilsonMoment.tilted
#print axioms XuGap.WilsonMoment.invariant
