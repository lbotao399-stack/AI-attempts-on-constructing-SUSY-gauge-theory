import XuGap.ContactTransport
import XuGap.TwistedWord
import XuGap.VacuumParity

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Every coefficient of the original and centered characteristic functions
-/

variable {n k : ℕ} [NeZero n]

def bareSource (U : Config n) : Ket (Slot n) := (original U).comp tilt

def centeredSource (U : Config n) : Ket (Slot n) :=
  times (auxiliary n) (bareSource U)

theorem bare_coefficient (U : Config n) (f : Fin k → Test (Slot n)) :
    bareSource U (blade f) = leftSourceCoefficient U masslessTuning k f := by
  rw [bareSource,LinearMap.comp_apply,tilt_blade,map_smul,smul_eq_mul,original,field_read,
    leftSourceCoefficient]
  rcases Nat.even_or_odd k with h | h
  · rw [phase_even h]
  · rw [field_odd h,mul_zero,mul_zero]

theorem centered_coefficient (U : Config n) (f : Fin k → Test (Slot n)) :
    centeredSource U (blade f) =
      (-Complex.I)^k * original U (visit charge (List.ofFn f) 1) :=
  left_shift auxiliary_shear (original U) f

theorem centered_gaussian (e : Even n) (U : Config n) (f : Fin k → Test (Slot n)) :
    centeredSource U (blade f) =
      (-Complex.I)^k * jointRead 0 (List.ofFn f) (original U) (gaussian (-charge)) := by
  rw [center_aux e,centered_coefficient]

theorem contact_restore (U : Config n) :
    times (contact n) (centeredSource U) = bareSource U := by
  rw [centeredSource,times_mul,auxiliary_cancel,times_one]

theorem exact_contact (U : Config n) (f : Fin k → Test (Slot n)) :
    leftSourceCoefficient U masslessTuning k f =
      centeredSource U (sourceAction (contact n) (blade f)) := by
  rw [← bare_coefficient,← contact_restore]
  rfl

theorem centered_vacuum (U : Config n) :
    centeredSource U 1 = vacuum U masslessTuning := by
  change original U (tilt (sourceAction (auxiliary n) 1)) = _
  rw [auxiliary_shear.empty,tilt_empty,original_empty]

#print axioms XuGap.OriginalMeasure.Occupied.bare_coefficient
#print axioms XuGap.OriginalMeasure.Occupied.centered_coefficient
#print axioms XuGap.OriginalMeasure.Occupied.centered_gaussian
#print axioms XuGap.OriginalMeasure.Occupied.contact_restore
#print axioms XuGap.OriginalMeasure.Occupied.exact_contact
#print axioms XuGap.OriginalMeasure.Occupied.centered_vacuum

end XuGap.OriginalMeasure.Occupied
