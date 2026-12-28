import XuGap.AuxiliaryShift
import XuGap.CenteredEquation

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Two-sided auxiliary identity on every ordered word

The auxiliary ket is the ordered Gaussian with skew matrix −C,
normalized by its literal vacuum one. Its opposite has matrix C.
-/

variable {I : Type} [Fintype I] {k : ℕ}

theorem centered_zero (f : Test I) (a : Bra I) :
    centered 0 f a = raw f a := by
  rw [centered_apply,Matrix.vecMul_zero,map_zero,LinearMap.zero_apply,add_zero]

theorem raw_visit (l : List (Test I)) (a : Bra I) :
    visit 0 l a = a * (l.map gen).prod := by
  induction l generalizing a with
  | nil => exact (mul_one a).symm
  | cons x l ih =>
    rw [visit_cons,centered_zero,raw_apply,ih,List.map_cons,List.prod_cons,mul_assoc]

theorem visit_blade (f : Fin k → Test I) :
    visit 0 (List.ofFn f) 1 = blade f := by
  rw [raw_visit,one_mul,List.map_ofFn,blade,ExteriorAlgebra.ιMulti_apply]
  rfl

variable {n : ℕ} [NeZero n]

theorem center_aux (e : Even n) (W : Ket (Slot n)) (l : List (Test (Slot n))) :
    jointRead 0 l W (gaussian (-charge)) = W (visit charge l 1) := by
  rw [auxiliary_shift _ (minus_auxiliary e),zero_add]

theorem restore_aux (e : Even n) (W : Ket (Slot n)) (l : List (Test (Slot n))) :
    jointRead charge l W (gaussian charge) = W (visit 0 l 1) := by
  rw [auxiliary_shift _ (plus_auxiliary e),add_neg_cancel]

theorem raw_auxiliary (e : Even n) (U : Config n) (f : Fin k → Test (Slot n)) :
    jointRead charge (List.ofFn f) (original U) (gaussian charge) =
      fieldWord U masslessTuning k f := by
  rw [restore_aux e,visit_blade,original,field_read]

theorem empty_auxiliary (e : Even n) (U : Config n) :
    jointRead 0 [] (original U) (gaussian (-charge)) = vacuum U masslessTuning := by
  rw [center_aux e]
  exact original_empty

#print axioms XuGap.OriginalMeasure.Occupied.centered_zero
#print axioms XuGap.OriginalMeasure.Occupied.raw_visit
#print axioms XuGap.OriginalMeasure.Occupied.visit_blade
#print axioms XuGap.OriginalMeasure.Occupied.center_aux
#print axioms XuGap.OriginalMeasure.Occupied.restore_aux
#print axioms XuGap.OriginalMeasure.Occupied.raw_auxiliary
#print axioms XuGap.OriginalMeasure.Occupied.empty_auxiliary

end XuGap.OriginalMeasure.Occupied
