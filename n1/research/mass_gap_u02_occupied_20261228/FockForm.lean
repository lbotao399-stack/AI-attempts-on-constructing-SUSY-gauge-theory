import XuGap.SourceChart
import XuGap.PhysicalList
import XuGap.FormDefinite

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# The physical coefficient Hilbert form and the reference bra

The coefficient chart is bijective. Pull the positive-definite form
in original slot order back to the field-dual presentation.
-/

variable {I : Type} [DecidableEq I]

theorem unit_form (W : Ket I) (l : List I) (a : Bra I) :
    formAt unitSource W l a = conj (unitSource a) * W a := by
  induction l generalizing a with
  | nil => rfl
  | cons i l ih => rw [formAt,ih,ih,unit_raw,map_zero,zero_mul,add_zero]

variable {n : ℕ} [NeZero n]

def fockForm (F : Ket (Slot n)) : Ket (Slot n) →ₗ[ℂ] ℂ :=
  (pairingAt (physicalList n) 1 (chart n F)).comp (chart n).toLinearMap

theorem fock_coefficients (F G : Ket (Slot n)) :
    fockForm F G = formAt (chart n F) (chart n G) (physicalList n) 1 := rfl

theorem fock_conj (F G : Ket (Slot n)) :
    conj (fockForm F G) = fockForm G F := form_conj _ _ _ _

theorem fock_positive {F : Ket (Slot n)} (hF : F ≠ 0) : 0 < (fockForm F F).re :=
  form_positive physical_all ((map_ne_zero_iff (chart n) (chart n).injective).mpr hF)

theorem fock_real (F : Ket (Slot n)) : ((fockForm F F).re : ℂ) = fockForm F F :=
  form_real _ _ _

theorem reference_bra (e : Even n) (F : Ket (Slot n)) : fockForm (reference n) F = F 1 := by
  rw [fock_coefficients,chart_reference e,unit_form,unit_empty,map_one,one_mul,chart_empty]

theorem reference_unit (e : Even n) : fockForm (reference n) (reference n) = 1 := by
  rw [reference_bra e]
  exact (plus_auxiliary e).vacuum

#print axioms XuGap.OriginalMeasure.Occupied.unit_form
#print axioms XuGap.OriginalMeasure.Occupied.fock_coefficients
#print axioms XuGap.OriginalMeasure.Occupied.fock_conj
#print axioms XuGap.OriginalMeasure.Occupied.fock_positive
#print axioms XuGap.OriginalMeasure.Occupied.fock_real
#print axioms XuGap.OriginalMeasure.Occupied.reference_bra
#print axioms XuGap.OriginalMeasure.Occupied.reference_unit

end XuGap.OriginalMeasure.Occupied
