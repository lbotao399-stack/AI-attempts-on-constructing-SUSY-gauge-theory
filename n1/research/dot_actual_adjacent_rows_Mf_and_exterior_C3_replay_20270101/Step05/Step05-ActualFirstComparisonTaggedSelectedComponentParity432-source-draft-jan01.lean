import Step05ActualComparisonTaggedOriginalSymbol432
import ActualChronologicalProjectedSupport432
import ActualLemma11UsedComponentGaussian432

/-! True comparison half-CAR local contact joins original
selected region/source records of the first physical MID slots.
The actual full region support retains all deleted signed slots. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Paper.ActualAuthorGeneratedExteriorRead432
open OriginalActualThreeListArgumentMatrices948
open XuGap.ActualWickOrderedRecords851 XuGap.ActualGeneratedSeedGeometry851
variable {N M:ℕ+}{I Seed K Optional:Type*}
 [DecidableEq Seed][DecidableEq K][DecidableEq Optional]
variable (L:ℕ)(cutN:Paper.Lattice N)
variable (S:ActualFiniteGasSelection (Seed:=Seed)(K:=K)(Optional:=Optional))
variable (D:ActualSelectedGasKey S→ActualOutputDecoratedRead N M)
variable (slot:I→SignedSlot (Slot N))(origin:I→ActualSelectedGasKey S)

def actualComparisonPhysicalSite432 (p:SignedSlot (Slot N)):Paper.Lattice N:=
  ((slotEquiv N).symm (actualComparisonUnderlying432 p)).1

theorem actualFirstComparisonTaggedComponentParity432
    (l:List I)(t:ActualTaggedRawCenteredTerm432 I)
    (ht:t∈actualComparisonTaggedOriginalRoster432 slot l)(hn:t.scalar≠0)
    (hsite:∀i∈l,Paper.fineSite (actualComparisonPhysicalSite432 (slot i))∈
      decoratedSupport N (D (origin i)).fine)
    (Γ:ActualPhysicalComponent N M L cutN S D):
    let component:=fun i=>actualPhysicalComponentOf N M L cutN S D (origin i)
    (t.survivors.filter (fun i=>component i=Γ)).length%2=
      (l.filter (fun i=>component i=Γ)).length%2:=by
  classical
  intro component
  have ht':t∈actualTaggedRawCenter432 (fun i=>signedBasis _ (slot i))
      (-actualComparisonBilin) l:=ht
  have hnodes:=actualTaggedRawCenterNodes432
    (fun i=>signedBasis _ (slot i)) (-actualComparisonBilin) l t ht'
  apply actualTaggedRawCenterComponentParity432 component Γ l t.survivors t.contacts hnodes
  intro p hp
  have hB:=actualTaggedRawCenterContactsNonzero432
    (fun i=>signedBasis _ (slot i)) (-actualComparisonBilin) l t ht' hn p hp
  have hB':actualComparisonBilin (signedBasis _ (slot p.1)) (signedBasis _ (slot p.2))≠0:=by
    simpa using hB
  have hs:=actualComparisonBasisContactSameSlot432 _ _ hB'
  have hp1:p.1∈l:=hnodes.mem_iff.mp (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨p,hp,by simp [actualTaggedRawContactNodes432]⟩))
  have hp2:p.2∈l:=hnodes.mem_iff.mp (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨p,hp,by simp [actualTaggedRawContactNodes432]⟩))
  apply (actualPhysicalComponentOf_exact N M L cutN S D _ _).mpr
  apply actualProjectedSameCell_join N M L cutN D (origin p.1) (origin p.2)
    (Paper.fineSite (actualComparisonPhysicalSite432 (slot p.1)))
    (Paper.fineSite (actualComparisonPhysicalSite432 (slot p.2))) (hsite p.1 hp1) (hsite p.2 hp2)
  unfold actualComparisonPhysicalSite432
  rw [hs]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstComparisonTaggedComponentParity432
