import XuGap.RowAdjoint
import XuGap.FormPositive

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Positive definiteness on the whole exterior dual

Stability of the radical under row insertions reduces the full
statement to the vacuum coordinate by exterior induction.
-/

variable {I : Type} [Fintype I] [DecidableEq I] {l : List I}

theorem radical_insert (hl : AllSlots l) (F : Ket I) (h : (formAt F F l 1).re = 0)
    (f : Test I) :
    (formAt (F.comp (raw f)) (F.comp (raw f)) l 1).re = 0 := by
  rw [adjoint_row hl,(form_radical _ _ _ h).2]
  rfl

theorem radical_vanish (hl : AllSlots l) (a : Bra I) (F : Ket I)
    (h : (formAt F F l 1).re = 0) : F a = 0 := by
  induction a using CliffordAlgebra.right_induction generalizing F with
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one,map_smul,(form_radical _ _ _ h).1,smul_zero]
  | add a b ih jh => rw [map_add,ih F h,jh F h,add_zero]
  | mul_ι f a ih => exact ih (F.comp (raw f)) (radical_insert hl F h f)

theorem form_definite (hl : AllSlots l) (F : Ket I) :
    (formAt F F l 1).re = 0 ↔ F = 0 := by
  constructor
  · exact fun h => LinearMap.ext fun a => radical_vanish hl a F h
  · intro h
    rw [h,← pairing_apply,map_zero]
    rfl

theorem form_positive (hl : AllSlots l) {F : Ket I} (h : F ≠ 0) :
    0 < (formAt F F l 1).re :=
  lt_of_le_of_ne (form_nonnegative _ _ _) (Ne.symm (mt (form_definite hl F).mp h))

#print axioms XuGap.OriginalMeasure.Occupied.radical_insert
#print axioms XuGap.OriginalMeasure.Occupied.radical_vanish
#print axioms XuGap.OriginalMeasure.Occupied.form_definite
#print axioms XuGap.OriginalMeasure.Occupied.form_positive

end XuGap.OriginalMeasure.Occupied
