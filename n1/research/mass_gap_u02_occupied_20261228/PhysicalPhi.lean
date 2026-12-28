import XuGap.PairedWedge

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# The physical coefficient map defined by source words

Define the map directly by matrix elements, before using the
chart identity. The exterior lift enforces full alternation.
-/

open ExteriorAlgebra

variable {n k : ℕ}

theorem slotX_twice (u : Test (Slot n)) : slotX n u * slotX n u = 0 := by
  apply LinearMap.ext
  intro V
  apply LinearMap.ext
  intro a
  rw [Module.End.mul_apply,slotX_apply,slotX_apply,centered_repeat charge_transpose,
    map_zero,mul_zero,mul_zero,LinearMap.zero_apply,LinearMap.zero_apply]

def slotAction (n : ℕ) : Bra (Slot n) →ₐ[ℂ] Mode (Slot n) :=
  ExteriorAlgebra.lift ℂ ⟨slotX n,slotX_twice⟩

theorem slot_word (f : Fin k → Test (Slot n)) :
    slotAction n (blade f) = actWord (slotX n) (List.ofFn f) := by
  rw [blade,ιMulti_apply,map_list_prod,List.map_ofFn,actWord,List.map_ofFn]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  rw [Function.comp_apply,Function.comp_apply,slotAction,lift_ι_apply]

variable [NeZero n]

def physicalPhi (Ω Ψ : Ket (Slot n)) : Ket (Slot n) where
  toFun a := fockForm Ω (slotAction n a Ψ)
  map_add' a b := by rw [map_add,LinearMap.add_apply,map_add]
  map_smul' c a := by rw [map_smul,LinearMap.smul_apply,map_smul,RingHom.id_apply]

theorem phi_coefficient (Ω Ψ : Ket (Slot n)) (f : Fin k → Test (Slot n)) :
    physicalPhi Ω Ψ (blade f) = fockForm Ω (actWord (slotX n) (List.ofFn f) Ψ) := by
  rw [← slot_word]
  rfl

theorem phi_unitary (e : Even n) (V : Ket (Slot n)) :
    physicalPhi (reference n) V = chart n V := by
  apply blade_ext
  intro k f
  rw [phi_coefficient,phi_ordered e]

theorem phi_inner (e : Even n) (F G : Ket (Slot n)) :
    formAt (physicalPhi (reference n) F) (physicalPhi (reference n) G) (physicalList n) 1 =
      fockForm F G := by rw [phi_unitary e,phi_unitary e]; rfl

theorem phi_bijective (e : Even n) :
    Function.Bijective (physicalPhi (reference n)) := by
  rw [show physicalPhi (reference n) = ⇑(chart n) from funext (phi_unitary e)]
  exact (chart n).bijective

#print axioms XuGap.OriginalMeasure.Occupied.slotX_twice
#print axioms XuGap.OriginalMeasure.Occupied.slot_word
#print axioms XuGap.OriginalMeasure.Occupied.phi_coefficient
#print axioms XuGap.OriginalMeasure.Occupied.phi_unitary
#print axioms XuGap.OriginalMeasure.Occupied.phi_inner
#print axioms XuGap.OriginalMeasure.Occupied.phi_bijective

end XuGap.OriginalMeasure.Occupied
