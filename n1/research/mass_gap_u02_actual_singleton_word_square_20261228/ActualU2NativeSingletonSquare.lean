import XuGap.ActualU2SingletonSquareIndex
import XuGap.ActualU2NativeOccupationSquare
namespace XuGap.ActualU2NativeSingletonSquare
noncomputable section
open scoped Matrix BigOperators
open ActualFiniteSU2OverlapU01 ActualU2ChargeOrientation ActualU2PairParticleHole
open ActualU2NativeQuaternionicBasis ActualU2QuaternionicBasis ActualU2NativeOccupiedWedge ActualU2NativeOccupationMatrix
open ActualU2PairedTopRecursion
open ActualU2IndividualOccupationRead ActualU2PairPfStandard ActualU2NativeParticleHole
open ActualU2NativeWordMinorIdentity ActualU2SingletonSquareIndex ActualU2NativeOccupationSquare
open ActualU2ActualParticleHoleWick ActualU2ReferenceBra ActualU2OccupationWordTransition
open ActualU2RestrictedSquareCoefficient ActualU2OccupationSubsetCoefficient
variable {n K:ℕ} [NeZero n]
def nativeSingletonWordRead (L:List (Euc n×Euc n)) (tested:Finset (Fin (pairCount n)))
    (T:Finset (PairSlot (pairCount n))) (e:Fin K≃PlusSlot (nativePlus n)):ℂ:=
  pairedReferenceBra (nativePlus n) e
      (xCoordinateWord (nativePlus n) (singletonWord T tested) (pairWedge (pairedColumns L)))
theorem native_singleton_square_coordinate_support (U:Config n) (L:List (Euc n×Euc n))
    (hL:GoodPairs nativeAntiunitary (occupiedRange U) L)
    (tested:Finset (Fin (pairCount n))) (e:Fin K≃PlusSlot (nativePlus n)):
    let fixed:=fixedPlus (nativePlus n) tested
    (∑ T:Finset (PairSlot (pairCount n)),if selectedPairExponent T=requiredExponent tested fixed then
        star (nativeSingletonWordRead L tested T e)*nativeSingletonWordRead L tested T e else 0)=
      ∑ A∈(Finset.univ.filter fun A:Finset (Fin (pairCount n))=>A\tested=fixed),
        pairedOccupationCoefficient (nativeOccupiedMatrix L) A*
        pairedOccupationCoefficient (nativeOccupiedMatrix L) (fixed∪(tested\A)) := by
  dsimp only
  rw [←native_occupation_minor_square U L hL tested _ (fixedPlus_disjoint _ _)]
  apply Finset.sum_congr rfl
  intro T _
  by_cases h:selectedPairExponent T=requiredExponent tested (fixedPlus (nativePlus n) tested)
  · rw [if_pos h]
    have he:=native_word_minor_weight L (singletonWord T tested) T e
      (singleton_word_support (nativePlus n) tested T h)
    change star (nativeSingletonWordRead L tested T e)*nativeSingletonWordRead L tested T e=_ at he
    rw [he]
    by_cases hc:T.card=Fintype.card (PairIndex L.length)
    · simp [hc,h]
    · have hc' : ¬T.card=L.length*2:=by simpa [PairIndex] using hc
      simp [hc,h,individualOccupationWeight,hc']
  · simp [h]
#print axioms native_singleton_square_coordinate_support
end
end XuGap.ActualU2NativeSingletonSquare
