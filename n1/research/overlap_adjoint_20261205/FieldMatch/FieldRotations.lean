import SpinRows
import LocalBounds.FrameRotate
import XuGap.FiniteSpinOrbit

/-!
# Recover the real-smear rotation action from the strict spin multiplet

The fundamental columns determine the action on every tensor field.
Choice of a lift in the covering group drops out before using the
rotation on the exceptional primitive.
-/
noncomputable section
open MeasureTheory Filter Topology Matrix
open scoped InnerProductSpace ComplexConjugate Matrix MatrixGroups
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient

set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 4900

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z : ContinuumSector J L ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
    [MeasurableSpace L] {B : SpinKinematics Z.action}
    {R : SpinSlots 1 5 →ₗ[ℂ] V} (A : SpinMultiplet C B R)

theorem matrix_unit (h : SL2) : unitSpin (h:Mat2).mulVecLin := by
  have d : (h:Mat2).det = 1 := h.property
  rw [Matrix.det_fin_two] at d
  simpa only [unitSpin,Matrix.mulVecLin_apply,spinUnit,mulVec_single_one,
    Matrix.transpose_apply,mul_comm] using d

def liftMatrix (B : SpinKinematics Z.action) (h : SL2) : L :=
  (B.full _ (matrix_unit h)).choose

theorem lift_read (B : SpinKinematics Z.action) (h : SL2) :
    B.matrix (liftMatrix B h) = (h:Mat2).mulVecLin :=
  (B.full _ (matrix_unit h)).choose_spec

theorem lift_columns (B : SpinKinematics Z.action) (r : SU2) (j : Fin 2) :
    B.matrix (liftMatrix B r.val) (spinUnit j) = components (Compose.spinColumn r j) := by
  rw [lift_read,Matrix.mulVecLin_apply,spinUnit,mulVec_single_one]
  funext i
  fin_cases i <;> simp [components,Compose.spinColumn]

def fieldTurn (a : L) : V ≃ₗ[ℂ] V where
  toLinearMap := A.act a
  invFun := A.act a⁻¹
  left_inv x := by
    change A.act a⁻¹ (A.act a x) = x
    rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply]
  right_inv x := by
    change A.act a (A.act a⁻¹ x) = x
    rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,Module.End.one_apply]

def fieldRotations (h : A.tensorFields) : SU2 →* (V ≃ₗ[ℂ] V) where
  toFun r := fieldTurn A (liftMatrix B r.val)
  map_one' := by
    have e : A.act (liftMatrix B 1) = A.act 1 := A.factors h (by
      rw [lift_read,SpecialLinearGroup.coe_one,mulVecLin_one,map_one]; rfl)
    apply LinearEquiv.ext
    intro x
    change A.act (liftMatrix B 1) x = x
    rw [e,map_one,Module.End.one_apply]
  map_mul' r t := by
    have e : A.act (liftMatrix B (r.val*t.val)) =
        A.act (liftMatrix B r.val * liftMatrix B t.val) := A.factors h (by
      rw [lift_read,SpecialLinearGroup.coe_mul,mulVecLin_mul,map_mul,lift_read,lift_read]
      rfl)
    apply LinearEquiv.ext
    intro x
    change A.act (liftMatrix B (r.val*t.val)) x =
      A.act (liftMatrix B r.val) (A.act (liftMatrix B t.val) x)
    rw [e,map_mul,Module.End.mul_apply]

theorem rotation_primitive (h : A.tensorFields) (z : UniformGradient.Z)
    (hz : det z (perp z) = 1) :
    fieldRotations A h (spinTurn z hz) F.Bstar = R (dottedQuartic (components (bar z))) := by
  change A.act (liftMatrix B (spinTurn z hz).val) F.Bstar = _
  rw [A.exceptional,lift_columns]
  have e : Compose.spinColumn (spinTurn z hz) 0 = bar z := by
    rfl
  rw [e]

theorem rotations (h : A.tensorFields) : pointRotations F (fieldRotations A h) := by
  refine ⟨?_,?_,?_⟩
  · intro r i j
    have k := A.axial (liftMatrix B r.val) (spinUnit i,spinUnit j)
    have e : F.axialState (spinUnit i,spinUnit j) = F.J i j := by
      rw [PointMultiplet.axialState,PointMultiplet.axialForm,spinColumn_unit,spinColumn_unit]
      rfl
    rw [e,SpinKinematics.row,dottedMap_unit,lift_columns,lift_columns,F.axial_slots_read] at k
    exact k
  · intro r i x
    have k := A.right (liftMatrix B r.val) (spinUnit i) x
    have e : F.rightHook.q (spinUnit i) = F.bar i := spinColumn_unit F.bar i
    rw [e,dottedMap_unit,lift_columns] at k
    exact k
  intro r i j x
  have k := A.derivative (liftMatrix B r.val) (spinUnit i) (spinUnit j) x
  rw [HookFrame.direction_unit,HookFrame.slot_p,dottedMap_unit,lift_columns,
    lift_columns,HookFrame.direction_read] at k
  simp only [D1.mix,D1.pz,LinearMap.add_apply,LinearMap.smul_apply]
  exact k

#print axioms XuGap.EnergyUnits.rotations
#print axioms XuGap.EnergyUnits.matrix_unit
#print axioms XuGap.EnergyUnits.lift_read
#print axioms XuGap.EnergyUnits.lift_columns
#print axioms XuGap.EnergyUnits.rotation_primitive
end EnergyUnits
end XuGap
