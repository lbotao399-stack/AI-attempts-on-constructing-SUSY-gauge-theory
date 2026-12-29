import XuGap.NativeOriginalB7BoostCompatibility947
import XuGap.SpinLift

/-! The two boosts agree on every measured field even when the matrix map has a kernel. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 1800000
set_option maxRecDepth 5400

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    {P : PointParity R} {B₀ : TensorBasis V} (D : TensorLaw P B₀)

theorem same_inverse_matrix {g l : Λ} (e : B.matrix g = B.matrix l) :
    B.matrix g⁻¹ = B.matrix l⁻¹ := by
  calc
    _ = B.matrix g⁻¹ * (B.matrix l * B.matrix l⁻¹) := by rw [← map_mul,mul_inv_cancel,map_one,mul_one]
    _ = _ := by rw [← mul_assoc,← e,← map_mul,inv_mul_cancel,map_one,one_mul]

theorem rest_axis_matrix {u : WeylPair} (hu : spinRay u 0 = 1) (r : RestAxes B u) :
    B.matrix r.rot⁻¹ = B.matrix (B.rotateTo hu)⁻¹ := by
  apply nativeOriginal_spinMap_ext
  intro i
  rw [r.reverse]
  fin_cases i
  · change u = B.matrix (B.rotateTo hu)⁻¹ (spinUnit 0)
    rw [← B.rotated_first hu,B.action_cancel]
  change spinAxes u 1 = B.matrix (B.rotateTo hu)⁻¹ (spinUnit 1)
  rw [nativeOriginal_spinAxes_partner,← B.rotated_second hu,B.action_cancel]

theorem longitudinal_matrix (B : SpinKinematics Z.action) (t : ℝ) :
    B.matrix (B.forward t) = B.matrix (B.longitudinal t) := by
  rw [B.forward_symbol]
  apply nativeOriginal_spinMap_ext
  intro i
  fin_cases i
  · exact (longSpin_standard _).1.trans (B.diagonal t).choose_spec.1.symm
  exact (longSpin_standard _).2.trans (B.diagonal t).choose_spec.2.1.symm

include D in
theorem lab_action_agrees {u : WeylPair} (hu : spinRay u 0 = 1)
    (r : RestAxes B u) (t : ℝ) :
    R.act (B.labBoost hu t) = r.localAct R t := by
  have e := rest_axis_matrix hu r
  have e' : B.matrix r.rot = B.matrix (B.rotateTo hu) := by
    simpa only [inv_inv] using same_inverse_matrix e
  have h := same_inverse_matrix (longitudinal_matrix B t)
  rw [SpinKinematics.labBoost,map_mul,map_mul,← D.factors e,← D.factors h,← D.factors e']
  apply LinearMap.ext
  intro v
  simp only [RestAxes.localAct,PointLorentz.pull,Module.End.mul_apply,LinearMap.comp_apply]

#print axioms XuGap.NativeSchwartz.same_inverse_matrix
#print axioms XuGap.NativeSchwartz.rest_axis_matrix
#print axioms XuGap.NativeSchwartz.longitudinal_matrix
#print axioms XuGap.NativeSchwartz.lab_action_agrees
end XuGap.NativeSchwartz
