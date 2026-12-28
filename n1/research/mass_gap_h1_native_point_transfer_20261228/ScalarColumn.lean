import XuGap.PhysicalQuartic
import XuGap.PointPolar

/-! The undotted derivative of the anomaly scalar is determined by the axial current in every determinant-one dotted frame. -/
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
    {R : SpinSlots 1 5 →ₗ[ℂ] V}
    (A : SpinMultiplet C B R) {s : V} (sc : PointScalar F s)

omit [MeasurableSpace Λ] in
theorem scalar_column {x y z : WeylPair} (h : y 0*z 1 - y 1*z 0 = 1) (a : PointScalar F s) :
    (-1/(2*F.cX)) • (F.rightHook.q y (F.axialState (x,z)) -
      F.rightHook.q z (F.axialState (x,y))) = (1/2:ℂ) • (spinEval x F.Q s) := by
  rw [F.axial_slots_read, F.axial_slots_read]
  simp only [spinEval,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul]
  linear_combination (norm := module) x 0 • a.polar_minus h 0 + x 1 • a.polar_minus h 1

include sc A in
theorem transformed_column (g : Λ) (x : WeylPair) :
    A.act g (spinEval x F.Q s) = spinEval (B.matrix g x) F.Q s := by
  have a := scalar_column (x:=x) (y:=spinUnit 0) (z:=spinUnit 1)
    (by simp [spinUnit,Pi.single_apply]) sc
  have e := congrArg (A.act g) a
  simp only [map_smul,map_sub,A.right,A.axial,SpinKinematics.row] at e
  have hd : dottedMap (B.matrix g) (spinUnit 0) 0 * dottedMap (B.matrix g) (spinUnit 1) 1 -
      dottedMap (B.matrix g) (spinUnit 0) 1 * dottedMap (B.matrix g) (spinUnit 1) 0 = 1 := by
    have r : unitSpin (B.matrix g) := B.proper g
    unfold unitSpin at r
    simpa [dottedMap_unit,mul_comm] using congrArg conj r
  apply smul_right_injective V (show (1/2:ℂ) ≠ 0 by norm_num)
  exact e.symm.trans (scalar_column hd sc)

#print axioms XuGap.NativeSchwartz.scalar_column
#print axioms XuGap.NativeSchwartz.transformed_column
end XuGap.NativeSchwartz
