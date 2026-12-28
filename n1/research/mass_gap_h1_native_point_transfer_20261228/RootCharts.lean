import D4Bridge.ThreeTransforms

/-! Upper and lower root elements and the Weyl reflection. Group lifts need only realize the indicated spin matrices. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ENNReal Classical
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
variable (B : SpinKinematics Z.action)

def upperLift (z : ℂ) : Λ := (B.full _ (upper_unit z)).choose

theorem upper_matrix (z : ℂ) : B.matrix (upperLift B z) = upperSpin z :=
  (B.full _ (upper_unit z)).choose_spec

def weylLift : Λ := chartLift B true 0

theorem weyl_left : B.matrix (weylLift B) (spinUnit 0) = spinUnit 1 := by
  rw [weylLift,lift_matrix,chart_south]
  ext i
  fin_cases i <;> simp [spinUnit,Pi.single_apply]

theorem weyl_right : B.matrix (weylLift B) (spinUnit 1) = -spinUnit 0 := by
  rw [weylLift,lift_matrix,chartMatrix,if_pos rfl,spinColumn_unit]
  ext i
  fin_cases i <;> simp [spinUnit,Pi.single_apply]

def lowerLift (z : ℂ) : Λ := weylLift B * upperLift B (-z) * (weylLift B)⁻¹

theorem lower_left (z : ℂ) :
    B.matrix (lowerLift B z) (spinUnit 0) = spinUnit 0 + z • spinUnit 1 := by
  have e : B.matrix (weylLift B)⁻¹ (spinUnit 0) = -spinUnit 1 := by
    have h := congrArg (B.matrix (weylLift B)⁻¹) (weyl_right B)
    rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply,map_neg] at h
    rw [h,neg_neg]
  rw [lowerLift,map_mul,map_mul,Module.End.mul_apply,e,map_neg,Module.End.mul_apply,
    upper_matrix,upper_second,map_add,map_smul,weyl_left,weyl_right]
  module

theorem lower_right (z : ℂ) : B.matrix (lowerLift B z) (spinUnit 1) = spinUnit 1 := by
  have e : B.matrix (weylLift B)⁻¹ (spinUnit 1) = spinUnit 0 := by
    conv_lhs => rw [← weyl_left B,← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,
      Module.End.one_apply]
  rw [lowerLift,map_mul,map_mul,Module.End.mul_apply,e,Module.End.mul_apply,upper_matrix,
    upper_first,weyl_left]

#print axioms XuGap.NativeSchwartz.upperLift
#print axioms XuGap.NativeSchwartz.upper_matrix
#print axioms XuGap.NativeSchwartz.weylLift
#print axioms XuGap.NativeSchwartz.weyl_left
#print axioms XuGap.NativeSchwartz.weyl_right
#print axioms XuGap.NativeSchwartz.lowerLift
#print axioms XuGap.NativeSchwartz.lower_left
#print axioms XuGap.NativeSchwartz.lower_right
end XuGap.NativeSchwartz
