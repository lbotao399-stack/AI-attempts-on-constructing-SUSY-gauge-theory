import XuGap.ZeroModeSupport

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# The centered polynomial in field order and in source order

In field coordinates the plus contact product generates centered
rows. In left-source coordinates the inverse product does so.
-/

variable {n k : ℕ} [NeZero n]

def centeredField (U : Config n) : Ket (Slot n) := times (contact n) (original U)

theorem contact_move (u : Test (Slot n)) (a : Bra (Slot n)) :
    sourceAction (contact n) (raw u a) =
      centered charge u (sourceAction (contact n) a) := contact_shear.field u a

theorem tilt_contact (a : Bra (Slot n)) :
    sourceAction (contact n) (tilt a) = twisted (auxiliary n) a := by
  induction a using CliffordAlgebra.right_induction with
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one,map_smul,tilt_empty,map_smul,contact_shear.empty,
      map_smul,twisted,LinearMap.comp_apply,auxiliary_shear.empty,tilt_empty]
  | add a b ih jh => rw [map_add,map_add,ih,jh,map_add]
  | mul_ι u a ih =>
    change sourceAction (contact n) (tilt (raw u a)) = twisted (auxiliary n) (raw u a)
    rw [tilt_raw,map_smul,contact_move,ih,twisted_raw auxiliary_shear]

theorem centered_phase (U : Config n) : centeredSource U = (centeredField U).comp tilt := by
  apply LinearMap.ext
  intro a
  change original U (twisted (auxiliary n) a) = original U (sourceAction (contact n) (tilt a))
  rw [tilt_contact]

theorem centered_field_order (U : Config n) (f : Fin k → Test (Slot n)) :
    centeredSource U (blade f) = (-Complex.I)^k * centeredField U (blade f) := by
  rw [centered_phase,LinearMap.comp_apply,tilt_blade,map_smul,smul_eq_mul]

theorem centered_read (U : Config n) (f : Fin k → Test (Slot n)) :
    centeredField U (blade f) = original U (visit charge (List.ofFn f) 1) := by
  apply mul_left_cancel₀ (pow_ne_zero k (neg_ne_zero.mpr Complex.I_ne_zero))
  rw [← centered_field_order,centered_coefficient]

theorem bare_recovered (U : Config n) : times (auxiliary n) (centeredField U) = original U := by
  rw [centeredField,times_mul,contact_cancel,times_one]

#print axioms XuGap.OriginalMeasure.Occupied.contact_move
#print axioms XuGap.OriginalMeasure.Occupied.tilt_contact
#print axioms XuGap.OriginalMeasure.Occupied.centered_phase
#print axioms XuGap.OriginalMeasure.Occupied.centered_field_order
#print axioms XuGap.OriginalMeasure.Occupied.centered_read
#print axioms XuGap.OriginalMeasure.Occupied.bare_recovered

end XuGap.OriginalMeasure.Occupied
