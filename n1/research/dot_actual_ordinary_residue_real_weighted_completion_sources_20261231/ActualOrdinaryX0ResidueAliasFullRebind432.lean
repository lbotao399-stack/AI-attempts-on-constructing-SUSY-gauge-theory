import ActualOrdinaryX0ResidueAliasOccurrence432

/-! Exact whole actual residue matrix read on a literal alias
wave. Both first and ordered mean path sums use the identical
row-fibre equivalence of the positive occurrence bank, and the
actual complete rectangle Laurent polynomial. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix

theorem actualX0ResidueFirstAliasRead432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (l:HistAlias step.L)(a:Fin 4→ℂ)
    (x:Paper.Lattice (actualOrdinaryResiduePeriod432 step)):
    actualX0ResidueDistributedPhase432 step p x*
      ((actualPhysicalOccurrenceMatrix432 (actualX0FirstBankSource432 step)
        (actualX0FirstBankTarget432 (M:=1) step)
        (actualX0ResidueFirstPhaseSign432 step p) (actualX0FirstBankWeight432 step)).mulVec
          (actualX0ResidueAliasInput432 step l a)) x=
      actualPhysicalPairLaurent432 (actualOrdinaryStationaryRectangleLift432 step)
        (histAliasMomentum step.L p l) a
        (actualOrdinaryStationaryRectangleCentralMember432 step x):=by
  let u:=actualOrdinaryStationaryRectangleCentralMember432 step x
  let n:=ActualStationarySide432 step
  let R:=actualOrdinaryStationaryPatchRadius432 step
  rw [actualPhysicalOccurrenceMatrixRowAction432]
  rw [←(actualX0FirstRowFiberEquiv432 step x).symm.sum_comp]
  simp_rw [Fintype.sum_sigma']
  rw [←mul_assoc,mul_comm (actualX0ResidueDistributedPhase432 step p x),mul_assoc]
  simp_rw [Finset.mul_sum]
  change (actualX0FirstBankWeight432 step:ℂ)*
      (∑b:ActualOrdinaryStationaryRectangle432 step,∑π:FrameOrder,∑i:Fin 4,
        ∑k:ActualRectAxisOccurrence432 n u b i,
          let z:=actualRectAxisStoredEdge432 n π u b i k
          actualX0ResidueDistributedPhase432 step p x*
            (actualRectAxisSign432 n u b i*actualOrdinaryX0TruePhase432 step p x z*
              actualX0ResidueAliasInput432 step l a
                (actualOrdinaryPeriodicLift
                  (actualSmoothRoot step.L (actualOrdinaryJointParent432 (M:=1) step x))
                  (actualOrdinaryStationaryRectangleLift432 step z),i)))=_
  simp_rw [actualX0ResidueOrderedPairAlias432 step p l a x]
  unfold actualPhysicalPairLaurent432 actualX0FirstBankWeight432 actualRectPhase432
  have hCard:Fintype.card (ActualOrdinaryStationaryRectangle432 step)=n^4:=by
    simp [ActualOrdinaryStationaryRectangle432,n,ActualStationarySide432,Fintype.card_fun]
  have hOrder:Fintype.card FrameOrder=24:=by decide
  rw [hCard,hOrder]
  unfold actualRectRelativeLift432 actualOrdinaryStationaryRectangleLift432
  push_cast
  rfl

theorem actualX0ResidueMeanAliasRead432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (l:HistAlias step.L)(a:Fin 4→ℂ)
    (x:Paper.Lattice (actualOrdinaryResiduePeriod432 step)):
    actualX0ResidueDistributedPhase432 step p x*
      ((actualPhysicalOccurrenceMatrix432 (actualX0MeanBankSource432 step)
        (actualX0MeanBankTarget432 (M:=1) step)
        (actualX0ResidueMeanPhaseSign432 step p) (actualX0MeanBankWeight432 step)).mulVec
          (actualX0ResidueAliasInput432 step l a)) x=
      (1/(step.L:ℂ)^(4*step.J))*
        ∑d:ActualFirstVariableOffsetChoice step.L step.J,
          actualPhysicalPairLaurent432 (actualOrdinaryStationaryRectangleLift432 step)
            (histAliasMomentum step.L p l) a (actualStationarySampleMember432 step d):=by
  let n:=ActualStationarySide432 step
  let R:=actualOrdinaryStationaryPatchRadius432 step
  rw [actualPhysicalOccurrenceMatrixRowAction432]
  rw [←(actualX0MeanRowFiberEquiv432 step x).symm.sum_comp]
  simp_rw [Fintype.sum_sigma']
  rw [←mul_assoc,mul_comm (actualX0ResidueDistributedPhase432 step p x),mul_assoc]
  simp_rw [Finset.mul_sum]
  change (actualX0MeanBankWeight432 step:ℂ)*
      (∑d:ActualFirstVariableOffsetChoice step.L step.J,
        ∑b:ActualOrdinaryStationaryRectangle432 step,∑π:FrameOrder,∑i:Fin 4,
          ∑k:ActualRectAxisOccurrence432 n (actualStationarySampleMember432 step d) b i,
            let z:=actualRectAxisStoredEdge432 n π (actualStationarySampleMember432 step d) b i k
            actualX0ResidueDistributedPhase432 step p x*
              (actualRectAxisSign432 n (actualStationarySampleMember432 step d) b i*
                actualOrdinaryX0TruePhase432 step p x z*
                actualX0ResidueAliasInput432 step l a
                  (actualOrdinaryPeriodicLift
                    (actualSmoothRoot step.L (actualOrdinaryJointParent432 (M:=1) step x))
                    (actualOrdinaryStationaryRectangleLift432 step z),i)))=_
  simp_rw [actualX0ResidueOrderedPairAlias432 step p l a x]
  unfold actualPhysicalPairLaurent432 actualX0MeanBankWeight432 actualRectPhase432
  have hCard:Fintype.card (ActualOrdinaryStationaryRectangle432 step)=n^4:=by
    simp [ActualOrdinaryStationaryRectangle432,n,ActualStationarySide432,Fintype.card_fun]
  have hOrder:Fintype.card FrameOrder=24:=by decide
  rw [hCard,hOrder]
  unfold actualRectRelativeLift432 actualOrdinaryStationaryRectangleLift432
  push_cast
  rw [←Finset.mul_sum]
  ring

theorem actualX0ResidueMatrixAliasRead432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (l:HistAlias step.L)(a:Fin 4→ℂ)
    (x:Paper.Lattice (actualOrdinaryResiduePeriod432 step)):
    actualX0ResidueDistributedPhase432 step p x*
      ((actualX0ResiduePhaseMatrix432 step p).mulVec (actualX0ResidueAliasInput432 step l a)) x=
      actualRectangleCenteredPairMode432 step (histAliasMomentum step.L p l) a
        (actualA0FineResidue432 step x):=by
  unfold actualX0ResiduePhaseMatrix432 actualRectangleCenteredPairMode432
  rw [Matrix.sub_mulVec,Pi.sub_apply,mul_sub,actualX0ResidueFirstAliasRead432,
    actualX0ResidueMeanAliasRead432,actualRectangleCentralResidueMember432]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualX0ResidueMatrixAliasRead432
