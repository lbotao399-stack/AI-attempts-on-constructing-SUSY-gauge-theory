import XuGap.FockOperators

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Canonical anticommutation in original slot units
-/

variable {n : ℕ}

theorem slotXX (f g : Test (Slot n)) : slotX n f * slotX n g + slotX n g * slotX n f = 0 := by
  apply LinearMap.ext
  intro W
  apply LinearMap.ext
  intro a
  simp only [LinearMap.add_apply,Module.End.mul_apply,slotX_apply,LinearMap.zero_apply]
  rw [centered_anti charge_transpose g f,map_neg,mul_neg,mul_neg,neg_add_cancel]

theorem slotYY (f g : Test (Slot n)) : slotY n f * slotY n g + slotY n g * slotY n f = 0 := by
  apply LinearMap.ext
  intro W
  apply LinearMap.ext
  intro a
  simp only [LinearMap.add_apply,Module.End.mul_apply,slotY_apply,LinearMap.zero_apply]
  rw [remove_anti g f,map_neg,mul_neg,mul_neg,neg_add_cancel]

theorem slotXY (f z : Test (Slot n)) :
    slotX n f * slotY n z + slotY n z * slotX n f = (z ⬝ᵥ f) • (1 : Mode (Slot n)) := by
  apply LinearMap.ext
  intro W
  apply LinearMap.ext
  intro a
  simp only [LinearMap.add_apply,Module.End.mul_apply,slotX_apply,slotY_apply,
    LinearMap.smul_apply,Module.End.one_apply,smul_eq_mul]
  rw [← mul_assoc,← mul_assoc,neg_mul,mul_neg,Complex.I_mul_I,neg_neg,one_mul,one_mul,
    remove_centered,map_sub,map_smul,smul_eq_mul,sub_add_cancel]

theorem slot_delta (i j : Slot n) :
    slotX n (unitRow i) * slotY n (unitRow j) +
    slotY n (unitRow j) * slotX n (unitRow i) =
      if i = j then (1 : Mode (Slot n)) else 0 := by
  rw [slotXY,unit_pairing]
  by_cases e : i = j
  · rw [if_pos e.symm,if_pos e,one_smul]
  · rw [if_neg (Ne.symm e),if_neg e,zero_smul]

theorem reference_annihilated [NeZero n] (e : Even n) (f : Test (Slot n)) :
    slotX n f (reference n) = 0 := by
  apply (chart n).injective
  rw [chart_slotX,chart_reference e,map_zero]
  exact LinearMap.ext fun a => unit_raw f a

theorem reference_creation [NeZero n] (e : Even n) (f : Test (Slot n)) (V : Ket (Slot n)) :
    fockForm (reference n) (slotY n f V) = 0 := by
  rw [reference_bra e,slotY_apply,remove_empty,map_zero,mul_zero]

#print axioms XuGap.OriginalMeasure.Occupied.slotXX
#print axioms XuGap.OriginalMeasure.Occupied.slotYY
#print axioms XuGap.OriginalMeasure.Occupied.slotXY
#print axioms XuGap.OriginalMeasure.Occupied.slot_delta
#print axioms XuGap.OriginalMeasure.Occupied.reference_annihilated
#print axioms XuGap.OriginalMeasure.Occupied.reference_creation

end XuGap.OriginalMeasure.Occupied
