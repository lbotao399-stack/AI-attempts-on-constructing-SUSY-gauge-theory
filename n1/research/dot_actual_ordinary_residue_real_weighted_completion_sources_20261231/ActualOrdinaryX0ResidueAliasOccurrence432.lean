import ActualOrdinaryX0ResidueAliasPhaseRebind432

/-! True lifted occurrence-to-actual rectangle Laurent rebind.
All stored predecessor phase factors are paid per occurrence
before grouping. This bridges the residue Schur matrix to the
literal same X_{hl} alias coefficients. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators

def actualX0ResidueAliasInput432 (step:ActualOrdinaryHistoryStep)(l:HistAlias step.L)
    (a:Fin 4→ℂ):Paper.Lattice (actualOrdinaryResiduePeriod432 step)×Fin 4→ℂ:=
  fun e=>actualPhysicalCenteredMeshWave432 (actualOrdinaryResiduePeriod432 step)
    (actualX0ResidueAliasIndex432 step l) (((step.L-1)/2:ℕ):ℤ) e.1*a e.2

theorem actualX0ResidueAxisOccurrenceAlias432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (l:HistAlias step.L)(a:Fin 4→ℂ)
    (x:Paper.Lattice (actualOrdinaryResiduePeriod432 step))
    (u v:ActualOrdinaryStationaryRectangle432 step)(π:FrameOrder)(i:Fin 4)
    (k:ActualRectAxisOccurrence432 (ActualStationarySide432 step) u v i):
    let z:=actualRectAxisStoredEdge432 (ActualStationarySide432 step) π u v i k
    actualX0ResidueDistributedPhase432 step p x*
      (actualRectAxisSign432 (ActualStationarySide432 step) u v i*
        actualOrdinaryX0TruePhase432 step p x z*
        actualX0ResidueAliasInput432 step l a
          (actualOrdinaryPeriodicLift
            (actualSmoothRoot step.L (actualOrdinaryJointParent432 (M:=1) step x))
            (actualOrdinaryStationaryRectangleLift432 step z),i))=
      actualRectAxisOccurrencePhase432 (ActualStationarySide432 step)
        (actualOrdinaryStationaryPatchRadius432 step) π u v i k
        (histAliasMomentum step.L p l) a:=by
  dsimp only
  unfold actualX0ResidueAliasInput432 actualRectAxisOccurrencePhase432
  let z:=actualRectAxisStoredEdge432 (ActualStationarySide432 step) π u v i k
  have h:=actualX0ResidueLiftedAliasPhase432 step p l x z
  change _=_
  rw [show ∀d s p w a:ℂ,d*(s*p*(w*a))=s*(d*(p*w))*a by intros; ring]
  rw [h]

theorem actualX0ResidueOrderedPairAlias432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (l:HistAlias step.L)(a:Fin 4→ℂ)
    (x:Paper.Lattice (actualOrdinaryResiduePeriod432 step))
    (u v:ActualOrdinaryStationaryRectangle432 step)(π:FrameOrder):
    (∑i:Fin 4,∑k:ActualRectAxisOccurrence432 (ActualStationarySide432 step) u v i,
      let z:=actualRectAxisStoredEdge432 (ActualStationarySide432 step) π u v i k
      actualX0ResidueDistributedPhase432 step p x*
        (actualRectAxisSign432 (ActualStationarySide432 step) u v i*
          actualOrdinaryX0TruePhase432 step p x z*
          actualX0ResidueAliasInput432 step l a
            (actualOrdinaryPeriodicLift
              (actualSmoothRoot step.L (actualOrdinaryJointParent432 (M:=1) step x))
              (actualOrdinaryStationaryRectangleLift432 step z),i)))=
      actualRectPhase432 (ActualStationarySide432 step) (actualOrdinaryStationaryPatchRadius432 step)
        (histAliasMomentum step.L p l) u*
      actualPhysicalRouteWaveCoeff432 (histAliasMomentum step.L p l) a
        (actualOrderedLiftRoute π (actualOrdinaryStationaryRectangleLift432 step v-
          actualOrdinaryStationaryRectangleLift432 step u)):=by
  simp_rw [actualX0ResidueAxisOccurrenceAlias432]
  rw [←π.sum_comp (fun i=>∑k:ActualRectAxisOccurrence432 (ActualStationarySide432 step) u v i,
    actualRectAxisOccurrencePhase432 (ActualStationarySide432 step)
      (actualOrdinaryStationaryPatchRadius432 step) π u v i k (histAliasMomentum step.L p l) a)]
  exact (actualRectOrderedRouteOccurrencePolynomial432 (ActualStationarySide432 step)
    (actualOrdinaryStationaryPatchRadius432 step) π u v (histAliasMomentum step.L p l) a).symm

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualX0ResidueOrderedPairAlias432
