import XuGap.ActualU2CoordinateSaturation
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Set
namespace XuGap.ActualU2CoordinateExtension
noncomputable section
open scoped Matrix BigOperators
open Equiv ActualU2ComplementPf ActualU2CoordinateSaturation
def extendCoordinates (k r:ℕ) (g:Fin k→Fin (Nslots k r)) (h:Function.Injective g) :
    Equiv.Perm (Fin (Nslots k r)) := by
  classical
  let S:=Set.range g
  have hcard : Fintype.card S=k := by
    rw [←Fintype.card_congr (Equiv.ofInjective g h),Fintype.card_fin]
  have hc : Fintype.card (Sᶜ:Set (Fin (Nslots k r)))=r*2 := by
    rw [Fintype.card_compl_set,hcard,Fintype.card_fin]
    unfold Nslots
    omega
  exact (splitSlots k r).symm.trans ((Equiv.sumCongr (Equiv.ofInjective g h) (Fintype.equivOfCardEq ((Fintype.card_fin (r*2)).trans hc.symm))).trans (Equiv.Set.sumCompl S))
theorem extendCoordinates_prefix (k r:ℕ) (g:Fin k→Fin (Nslots k r)) (h:Function.Injective g) (j:Fin k) :
    extendCoordinates k r g h (splitSlots k r (.inl j))=g j := by
  simp [extendCoordinates]
theorem extendCoordinates_tail_outside (k r:ℕ) (g:Fin k→Fin (Nslots k r)) (h:Function.Injective g) (j:Fin (r*2)) :
    extendCoordinates k r g h (splitSlots k r (.inr j)) ∉ Set.range g := by
  simp only [extendCoordinates,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.sumCongr_apply,Sum.map_inr,Equiv.Set.sumCompl_apply_inr]
  exact ((Fintype.equivOfCardEq _ : Fin (r*2) ≃ ↥((Set.range g)ᶜ : Set (Fin (Nslots k r)))) j).property
#print axioms extendCoordinates
#print axioms extendCoordinates_prefix
#print axioms extendCoordinates_tail_outside
end
end XuGap.ActualU2CoordinateExtension
