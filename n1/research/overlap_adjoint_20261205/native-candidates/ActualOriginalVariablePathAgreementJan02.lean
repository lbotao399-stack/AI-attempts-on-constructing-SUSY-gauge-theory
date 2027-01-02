import ActualOriginalMaskedVariableWickJan02
import ActualOldFirstSharpWickReadAgreement432

/-! Exact variable numeric leaf agreement. Fourier coefficients
depend on the same fixed actual step history; only actual path
transports depend on held gauge links. All read labels, lifts and
weights are unchanged. Source candidate, pending strict replay. -/
noncomputable section
namespace Step17Source.Occupied.OriginalVariablePathAgreementJan02
open Step17Source.Occupied.Marked Step17Source.Occupied.Marked.VariableHistory
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open ActualCountablePathReadAgreement432
variable {N M:ℕ+}{Read:Type}{agree:Read→Prop}
variable (U V:Paper.GaugeField N)(cut:Paper.Lattice N)
variable (r:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ)
variable (hr:∀e,(∀b∈r e,agree b)→U e=V e)

def variableBandTransportAgreement (steps:List ActualOrdinaryHistoryStep):
    ActualCountablePathReadAgreement432
      (actualHistoryBandColorTransportBank steps U cut r stride a)
      (actualHistoryBandColorTransportBank steps V cut r stride a) agree where
  shape _ _:=Equiv.refl _
  sameLift _ _ _:=rfl
  sameReads _ _ _:=rfl
  sameWeight _ _ _:=rfl
  coefficient i j p hp:=by
    have ht:=actualOccupiedPaperTransportReads432 U V i.1
      (actualOccupiedOrderedRoute p.1 p.2)
      (actualReadFlatMapImp432 U V r hr _ hp)
    change actualHistoryBandBlockCoeff steps U cut i j p=
      actualHistoryBandBlockCoeff steps V cut i j p
    unfold actualHistoryBandBlockCoeff
    rw [ht]

def variableBandErrorAgreement (steps:List ActualOrdinaryHistoryStep)(η K:ℝ):
    ActualCountablePathReadAgreement432
      (actualHistoryBandColorErrorBank steps U cut η K r stride a)
      (actualHistoryBandColorErrorBank steps V cut η K r stride a) agree where
  shape _ _:=Equiv.refl _
  sameLift _ _ _:=rfl
  sameReads _ _ _:=rfl
  sameWeight _ _ _:=rfl
  coefficient i j p hp:=by
    have ht:=actualBandCappedDifferenceReads432 U V i.1 η K p.1
      (actualReadFlatMapImp432 U V r hr _ hp)
    change actualHistoryBandBlockErrorCoeff steps U cut η K i j p=
      actualHistoryBandBlockErrorCoeff steps V cut η K i j p
    unfold actualHistoryBandBlockErrorCoeff
    rw [ht]

def variableBandProjectionAgreement (steps:List ActualOrdinaryHistoryStep)(η K:ℝ):
    ActualCountablePathReadAgreement432
      (actualHistoryBandColorProjectionBank steps U cut η K r stride a)
      (actualHistoryBandColorProjectionBank steps V cut η K r stride a) agree :=
  ((refl ActualCountableColorPath.one).add
    ((variableBandTransportAgreement U V cut r stride a hr steps).mul
      (series actualBandBinomialCoefficient
        (fun j=>(variableBandErrorAgreement U V cut r stride a hr steps η K).pow j)))).scale (1/2)

def variableCorrectorAgreement (step:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(ζ:ℂ):
    ActualCountablePathReadAgreement432
      (actualHistoryCompressionCorrectorBank (M:=M) step tail ζ U cut r a)
      (actualHistoryCompressionCorrectorBank step tail ζ V cut r a) agree where
  shape _ _:=Equiv.refl _
  sameLift _ _ _:=rfl
  sameReads _ _ _:=rfl
  sameWeight _ _ _:=rfl
  coefficient i j p hp:=by
    have ht:=actualOccupiedPaperTransportReads432 U V
      (actualSpinCompressionFineSite step.L i)
      (canonicalRoute (actualSpinCompressionLift step.L step.hL i j p))
      (actualReadFlatMapImp432 U V r hr _ hp)
    simp only [actualHistoryCompressionCorrectorBank]
    rw [ht]

def variableParticleAgreement (step:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep):
    ActualCountablePathReadAgreement432
      (actualHistoryFreeParticleEndBank (M:=M) step tail U cut r a)
      (actualHistoryFreeParticleEndBank step tail V cut r a) agree where
  shape _ _:=Equiv.refl _
  sameLift _ _ _:=rfl
  sameReads _ _ _:=rfl
  sameWeight _ _ _:=rfl
  coefficient i j p hp:=by
    have ht:=actualOccupiedPaperTransportReads432 U V (actualSmoothRoot step.L i.1)
      (canonicalRoute (actualFreeEndLift step.L step.hL j p true))
      (actualReadFlatMapImp432 U V r hr _ hp)
    simp only [actualHistoryFreeParticleEndBank]
    rw [ht]

def variableHoleAgreement (step:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep):
    ActualCountablePathReadAgreement432
      (actualHistoryFreeHoleEndBank (M:=M) step tail U cut r a)
      (actualHistoryFreeHoleEndBank step tail V cut r a) agree where
  shape _ _:=Equiv.refl _
  sameLift _ _ _:=rfl
  sameReads _ _ _:=rfl
  sameWeight _ _ _:=rfl
  coefficient i j p hp:=by
    have ht:=actualOccupiedPaperTransportReads432 U V i.1
      (canonicalRoute (actualFreeEndLift step.L step.hL i p false))
      (actualReadFlatMapImp432 U V r hr _ hp)
    simp only [actualHistoryFreeHoleEndBank]
    rw [ht]

end Step17Source.Occupied.OriginalVariablePathAgreementJan02
end
#print axioms Step17Source.Occupied.OriginalVariablePathAgreementJan02.variableBandTransportAgreement
#print axioms Step17Source.Occupied.OriginalVariablePathAgreementJan02.variableBandErrorAgreement
#print axioms Step17Source.Occupied.OriginalVariablePathAgreementJan02.variableBandProjectionAgreement
#print axioms Step17Source.Occupied.OriginalVariablePathAgreementJan02.variableCorrectorAgreement
#print axioms Step17Source.Occupied.OriginalVariablePathAgreementJan02.variableParticleAgreement
#print axioms Step17Source.Occupied.OriginalVariablePathAgreementJan02.variableHoleAgreement
