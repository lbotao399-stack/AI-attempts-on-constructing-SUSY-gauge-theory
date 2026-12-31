import ActualOldHistoryPhysicalCell432
import ActualOldFirstPrimitivePathRelation432

/-! Exact later (nonempty prior history) physical numerical role
source: direct literal new primary-history constructors, same actual cumulative spin Fourier coefficient, actual
fixed translated complete path and current X/Ustar/Vstar callbacks.
No initial microscopic P or fabricated alternative flat symbol. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open ActualCountablePathReadAgreement432
noncomputable section
variable {N M:ℕ+}{Read:Type}{agree:Read→Prop}
variable (U V:Paper.GaugeField N)(cut:Paper.Lattice N)
variable (r:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ)
variable (hr:∀e,(∀b∈r e,agree b)→U e=V e)

def actualOldHistoryLiteralBandTransportAgreement432(hs:List ActualSmoothOccupiedStep):
    ActualCountablePathReadAgreement432
      (actualOldHistoryBandTransportBank432 hs U cut r stride a)
      (actualOldHistoryBandTransportBank432 hs V cut r stride a) agree where
  shape _ _:=Equiv.refl _
  sameLift _ _ _:=rfl
  sameReads _ _ _:=rfl
  sameWeight _ _ _:=rfl
  coefficient i j p hp:=by
    have hT:=actualOccupiedPaperTransportReads432 U V i.1
      (actualOccupiedOrderedRoute p.1 p.2)
      (actualReadFlatMapImp432 U V r hr _ hp)
    simp only [actualOldHistoryBandTransportBank432,actualOldHistoryBandBlockCoeff432]
    rw [hT]

def actualOldHistoryLiteralBandErrorAgreement432(hs:List ActualSmoothOccupiedStep)(η K:ℝ):
    ActualCountablePathReadAgreement432
      (actualOldHistoryBandErrorBank432 hs U cut η K r stride a)
      (actualOldHistoryBandErrorBank432 hs V cut η K r stride a) agree where
  shape _ _:=Equiv.refl _
  sameLift _ _ _:=rfl
  sameReads _ _ _:=rfl
  sameWeight _ _ _:=rfl
  coefficient i j p hp:=by
    have hT:=actualBandCappedDifferenceReads432 U V i.1 η K p.1
      (actualReadFlatMapImp432 U V r hr _ hp)
    simp only [actualOldHistoryBandErrorBank432,actualOldHistoryBandErrorCoeff432]
    rw [hT]

def actualOldHistoryLiteralBandProjectionAgreement432(hs:List ActualSmoothOccupiedStep)(η K:ℝ):
    ActualCountablePathReadAgreement432
      (actualOldHistoryBandProjectionBank432 hs U cut η K r stride a)
      (actualOldHistoryBandProjectionBank432 hs V cut η K r stride a) agree:=
  ((refl ActualCountableColorPath.one).add
    ((actualOldHistoryLiteralBandTransportAgreement432 U V cut r stride a hr hs).mul
      (series actualBandBinomialCoefficient
        (fun j=>(actualOldHistoryLiteralBandErrorAgreement432 U V cut r stride a hr hs η K).pow j)))).scale (1/2)

def actualOldHistoryLiteralCorrectorAgreement432(hs:List ActualSmoothOccupiedStep)
    (s:ActualSmoothOccupiedStep)(ζ:ℂ):
    ActualCountablePathReadAgreement432
      (actualOldHistoryCellCorrectorBank432 (M:=M) hs s ζ U cut r a)
      (actualOldHistoryCellCorrectorBank432 hs s ζ V cut r a) agree where
  shape _ _:=Equiv.refl _
  sameLift _ _ _:=rfl
  sameReads _ _ _:=rfl
  sameWeight _ _ _:=rfl
  coefficient i j p hp:=by
    have hT:=actualOccupiedPaperTransportReads432 U V (actualSpinCompressionFineSite s.L i)
      (canonicalRoute (actualSpinCompressionLift s.L s.positive i j p))
      (actualReadFlatMapImp432 U V r hr _ hp)
    simp only [actualOldHistoryCellCorrectorBank432]
    rw [hT]

def actualOldHistoryLiteralParticleAgreement432(hs:List ActualSmoothOccupiedStep)
    (s:ActualSmoothOccupiedStep):
    ActualCountablePathReadAgreement432
      (actualOldHistoryFreeParticleEndBank432 (M:=M) hs s U cut r a)
      (actualOldHistoryFreeParticleEndBank432 hs s V cut r a) agree where
  shape _ _:=Equiv.refl _
  sameLift _ _ _:=rfl
  sameReads _ _ _:=rfl
  sameWeight _ _ _:=rfl
  coefficient i j p hp:=by
    have hT:=actualOccupiedPaperTransportReads432 U V (actualSmoothRoot s.L i.1)
      (canonicalRoute (actualFreeEndLift s.L s.positive j p true))
      (actualReadFlatMapImp432 U V r hr _ hp)
    simp only [actualOldHistoryFreeParticleEndBank432]
    rw [hT]

def actualOldHistoryLiteralHoleAgreement432(hs:List ActualSmoothOccupiedStep)
    (s:ActualSmoothOccupiedStep):
    ActualCountablePathReadAgreement432
      (actualOldHistoryFreeHoleEndBank432 (M:=M) hs s U cut r a)
      (actualOldHistoryFreeHoleEndBank432 hs s V cut r a) agree where
  shape _ _:=Equiv.refl _
  sameLift _ _ _:=rfl
  sameReads _ _ _:=rfl
  sameWeight _ _ _:=rfl
  coefficient i j p hp:=by
    have hT:=actualOccupiedPaperTransportReads432 U V i.1
      (canonicalRoute (actualFreeEndLift s.L s.positive i p false))
      (actualReadFlatMapImp432 U V r hr _ hp)
    simp only [actualOldHistoryFreeHoleEndBank432]
    rw [hT]

end
end Step17Source.Occupied.Marked
