import Step05ActualTaggedComparisonCenterProvenance432
import ActualComparisonCanonicalCARCore432
import ActualLemma11UsedComponentGaussian432
import ActualAuthorGeneratedExteriorRead432

/-! Exact original comparison Clifford symbol on tagged original
physical signed slots; nonzero half-CAR only at same underlying
physical slot, so actual original region origins join. No raw reverse. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Paper.ActualAuthorGeneratedExteriorRead432
open OriginalActualThreeListArgumentMatrices948
open XuGap.ActualWickOrderedRecords851
variable {F:Type*}[DecidableEq F]

def actualComparisonUnderlying432 : SignedSlot F→F
  | .inl i=>i
  | .inr i=>i

theorem actualComparisonBilinBasisHalf432 (i j:SignedSlot F):
    actualComparisonBilin (signedBasis _ i) (signedBasis _ j)=actualComparisonHalfCAR i j:=by
  rw [actualComparisonBilin_basis,actualSignedContractionRead]

theorem actualComparisonBasisContactSameSlot432 (i j:SignedSlot F)
    (h:actualComparisonBilin (signedBasis _ i) (signedBasis _ j)≠0):
    actualComparisonUnderlying432 i=actualComparisonUnderlying432 j:=by
  rw [actualComparisonBilinBasisHalf432] at h
  cases i <;> cases j <;> simp [actualComparisonHalfCAR,actualComparisonUnderlying432] at h ⊢
  all_goals by_contra hn; exact h (by simp [hn])

theorem actualComparisonPhysicalWordExact432 (w:List (SignedSlot F)):
    actualComparisonCliffordVectorWord432 (actualComparisonQuadratic (F:=F))
      (w.map (signedBasis (SignedSlot F)))=actualComparisonCARWord w:=by
  induction w with
  | nil=>rfl
  | cons a w ih=>
    simp [actualComparisonCliffordVectorWord432,actualComparisonCARWord,List.map_map,
      Function.comp_def,←ih]

variable {I:Type*}(slot:I→SignedSlot F)

def actualComparisonTaggedOriginalRoster432 (l:List I):
    List (ActualTaggedRawCenteredTerm432 I):=
  actualTaggedComparisonCenter432 (fun i=>signedBasis _ (slot i)) actualComparisonBilin l

theorem actualComparisonTaggedOriginalRosterValue432 (l:List I):
    actualRawCenterTermSum432 ((actualComparisonTaggedOriginalRoster432 slot l).map
      (actualTaggedRawCenterForget432 (fun i=>signedBasis _ (slot i))))=
      actualComparisonCanonicalSymbol (l.map slot):=by
  unfold actualComparisonTaggedOriginalRoster432
  rw [actualTaggedComparisonCenterValue432 _ _ _ actualComparisonChangeFormProof]
  unfold actualComparisonCanonicalSymbol actualComparisonSymbolMap
  rw [←actualComparisonPhysicalWordExact432,List.map_map]
  rfl

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualComparisonTaggedOriginalRosterValue432
