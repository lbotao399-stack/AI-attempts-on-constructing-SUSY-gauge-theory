import ActualOccupiedComparisonGeneratorCore432
import B7ActualFirstCorrectedHeldRelativeSlotRegions432
import OriginalActualLocalGaugeComparison851

/-! Actual first corrected comparison region source parity. The
literal Duhamel quadratic word and original relative onsite bank
are even; reindexing signed physical slots does not change degree.
Arbitrary prior lists still require their original generator origin. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open OriginalActualThreeListArgumentMatrices948
open Step17Source.Occupied.Reindex
open XuGap.ActualLocalGaugeComparison851
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualCommonTreeGauge851
open XuGap.Sprint19

theorem actualRotationDuhamelWordEven432 {F:Type*}[Fintype F][DecidableEq F]
    (P1 P0 J:Matrix F F ℂ)
    (terms:List ((Bool×F×F)×SignedSlot F×SignedSlot F)):
    (actualRotationDuhamelWord P1 P0 J terms).2.length%2=0:=by
  unfold actualRotationDuhamelWord
  change (terms.flatMap fun p=>[p.2.1,p.2.2]).length%2=0
  induction terms with
  | nil=>rfl
  | cons a l ih=>simp only [List.flatMap_cons,List.length_append,List.length_cons,
      List.length_nil]; omega

theorem actualOriginalLocalGaugeTermEven432 {n:ℕ}(x:Site n)(r:SU2)(k:Key):
    (localTerm x r k).2.length%2=0:=by
  unfold localTerm
  simp only [List.length_append,creators,vacuumWord,removers,List.length_ofFn,List.length_reverse]
  have h:=k.property
  omega

theorem actualOriginalRelativeOldBankTermEven432 (N:ℕ+)(cut:Paper.Lattice N)
    (x:Paper.Lattice N)(r:Paper.SU2)
    (t:PhysicalComparisonTerm (Paper.Component N))
    (ht:t∈RelativeTreeOldBank.actualRelativeOldBank cut x r):
    t.2.length%2=0:=by
  unfold RelativeTreeOldBank.actualRelativeOldBank localTerms at ht
  obtain ⟨u,hu,rfl⟩:=List.mem_map.mp ht
  obtain ⟨k,hk,rfl⟩:=List.mem_map.mp hu
  simpa [RelativeTreeOldBank.relativeReindexTerm] using
    actualOriginalLocalGaugeTermEven432 ((siteEquiv N cut).symm x) (sourceLink r) k

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualRotationDuhamelWordEven432
#print axioms Step17Source.Occupied.Marked.actualOriginalRelativeOldBankTermEven432
