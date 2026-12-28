import XuGap.ActualU2NativeOccupationBraRead
import XuGap.ActualU2SingletonOccupationTransition
import XuGap.ActualU2ActualParticleHoleWick
import XuGap.ActualU2NativeParticleHole
set_option maxHeartbeats 2000000
namespace XuGap.ActualU2NativeWordMinorIdentity
noncomputable section
open scoped Matrix BigOperators
open ActualFiniteSU2OverlapU01 ActualU2ChargeOrientation ActualU2PairParticleHole
open ActualU2NativeQuaternionicBasis ActualU2QuaternionicBasis ActualU2NativeOccupiedWedge ActualU2NativeOccupationMatrix
open ActualU2OccupationCoordinateBra ActualU2LabeledMinorOrbit ActualU2IndividualOccupationRead
open ActualU2PairedTopRecursion ActualU2ExteriorBerezin ActualU2ReferenceBra ActualU2PairPfStandard
open ActualU2NativeOccupationBraRead ActualU2SingletonOccupationTransition ActualU2OccupiedWordMinorRead
open ActualU2OccupationWordTransition ActualU2ActualParticleHoleWick ActualU2NativeParticleHole
variable {n K:ℕ} [NeZero n]
def referenceEquiv {p:ℕ} (plus:Fin p→Bool):PlusSlot plus≃↥(referenceLines plus):=
  Equiv.subtypeEquivRight fun i=>by simp [referenceLines]
theorem reference_read_equiv {p:ℕ} (plus:Fin p→Bool) (e:Fin K≃PlusSlot plus):
    pairedReferenceBra plus e=occupationBra (referenceLines plus) (e.trans (referenceEquiv plus)) := by rfl
theorem native_word_minor_weight (L:List (Euc n×Euc n)) (V:List (PairSlot (pairCount n)))
    (T:Finset (PairSlot (pairCount n))) (e:Fin K≃PlusSlot (nativePlus n))
    (h:occupationTransition (nativePlus n) V T=some (referenceLines (nativePlus n))):
    let z:=pairedReferenceBra (nativePlus n) e
      (xCoordinateWord (nativePlus n) V (pairWedge (pairedColumns L)))
    star z*z=individualOccupationWeight (nativeOccupiedMatrix L) T := by
  dsimp only
  rw [reference_read_equiv]
  let R:=occupiedCoordinateRead (nativePlus n) V (referenceLines (nativePlus n)) (e.trans (referenceEquiv (nativePlus n)))
  change star (R (pairWedge (pairedColumns L)))*R (pairWedge (pairedColumns L))=_
  dsimp only [R]
  by_cases hc:T.card=Fintype.card (PairIndex L.length)
  · obtain ⟨a,ha,he⟩:=occupation_word_minor_read_unit (nativePlus n) V _ T
      (e.trans (referenceEquiv _)) (finProdFinEquiv.symm.trans (canonicalFrame (I:=PairIndex L.length) T hc)) h
    rw [he,LinearMap.smul_apply,native_selected_bra_minor,individualOccupationWeight,dif_pos hc]
    rcases ha with rfl|rfl <;> simp
  · let f:Fin T.card≃↥T:=(Fintype.equivFinOfCardEq (by simp)).symm
    obtain ⟨a,ha,he⟩:=occupation_word_minor_read_unit (nativePlus n) V _ T
      (e.trans (referenceEquiv _)) f h
    have hne:T.card≠L.length*2:=by simpa [PairIndex] using hc
    rw [he,LinearMap.smul_apply,native_bra_wrong_rank L T f hne,individualOccupationWeight,dif_neg hc]
    simp
#print axioms reference_read_equiv
#print axioms native_word_minor_weight
end
end XuGap.ActualU2NativeWordMinorIdentity
