import ActualOrdinaryCumulativeSameXBank432
import ActualOldFirstPrimitivePathRelation432

/-! Exact later (nonempty prior history) physical numerical role
source: same actual cumulative spin Fourier coefficient, actual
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

def actualOldHistoryBandTransportAgreement432(hs:List ActualSmoothOccupiedStep):
    ActualCountablePathReadAgreement432
      (actualSmoothHistoryBandColorTransportBank hs U cut r stride a)
      (actualSmoothHistoryBandColorTransportBank hs V cut r stride a) agree where
  shape _ _:=Equiv.refl _
  sameLift _ _ _:=rfl
  sameReads _ _ _:=rfl
  sameWeight _ _ _:=rfl
  coefficient i j p hp:=by
    have hT:=actualOccupiedPaperTransportReads432 U V i.1
      (actualOccupiedOrderedRoute p.1 p.2)
      (actualReadFlatMapImp432 U V r hr _ hp)
    simp only [actualSmoothHistoryBandColorTransportBank,actualSmoothHistoryBandBlockCoeff]
    rw [hT]

def actualOldHistoryBandErrorAgreement432(hs:List ActualSmoothOccupiedStep)(η K:ℝ):
    ActualCountablePathReadAgreement432
      (actualSmoothHistoryBandColorErrorBank hs U cut η K r stride a)
      (actualSmoothHistoryBandColorErrorBank hs V cut η K r stride a) agree where
  shape _ _:=Equiv.refl _
  sameLift _ _ _:=rfl
  sameReads _ _ _:=rfl
  sameWeight _ _ _:=rfl
  coefficient i j p hp:=by
    have hT:=actualBandCappedDifferenceReads432 U V i.1 η K p.1
      (actualReadFlatMapImp432 U V r hr _ hp)
    simp only [actualSmoothHistoryBandColorErrorBank,actualSmoothHistoryBandBlockErrorCoeff]
    rw [hT]

def actualOldHistoryBandProjectionAgreement432(hs:List ActualSmoothOccupiedStep)(η K:ℝ):
    ActualCountablePathReadAgreement432
      (actualSmoothHistoryBandColorProjectionBank hs U cut η K r stride a)
      (actualSmoothHistoryBandColorProjectionBank hs V cut η K r stride a) agree:=
  ((refl ActualCountableColorPath.one).add
    ((actualOldHistoryBandTransportAgreement432 U V cut r stride a hr hs).mul
      (series actualBandBinomialCoefficient
        (fun j=>(actualOldHistoryBandErrorAgreement432 U V cut r stride a hr hs η K).pow j)))).scale (1/2)

def actualOldHistoryCorrectorAgreement432(hs:List ActualSmoothOccupiedStep)
    (s:ActualSmoothOccupiedStep)(ζ:ℂ):
    ActualCountablePathReadAgreement432
      (actualSmoothHistoryCompressionCorrectorBank (M:=M) hs s ζ U cut r a)
      (actualSmoothHistoryCompressionCorrectorBank hs s ζ V cut r a) agree where
  shape _ _:=Equiv.refl _
  sameLift _ _ _:=rfl
  sameReads _ _ _:=rfl
  sameWeight _ _ _:=rfl
  coefficient i j p hp:=by
    have hT:=actualOccupiedPaperTransportReads432 U V (actualSpinCompressionFineSite s.L i)
      (canonicalRoute (actualSpinCompressionLift s.L s.positive i j p))
      (actualReadFlatMapImp432 U V r hr _ hp)
    simp only [actualSmoothHistoryCompressionCorrectorBank]
    rw [hT]

def actualOldHistoryParticleAgreement432(hs:List ActualSmoothOccupiedStep)
    (s:ActualSmoothOccupiedStep):
    ActualCountablePathReadAgreement432
      (actualSmoothHistoryFreeParticleEndBank (M:=M) hs s U cut r a)
      (actualSmoothHistoryFreeParticleEndBank hs s V cut r a) agree where
  shape _ _:=Equiv.refl _
  sameLift _ _ _:=rfl
  sameReads _ _ _:=rfl
  sameWeight _ _ _:=rfl
  coefficient i j p hp:=by
    have hT:=actualOccupiedPaperTransportReads432 U V (actualSmoothRoot s.L i.1)
      (canonicalRoute (actualFreeEndLift s.L s.positive j p true))
      (actualReadFlatMapImp432 U V r hr _ hp)
    simp only [actualSmoothHistoryFreeParticleEndBank]
    rw [hT]

def actualOldHistoryHoleAgreement432(hs:List ActualSmoothOccupiedStep)
    (s:ActualSmoothOccupiedStep):
    ActualCountablePathReadAgreement432
      (actualSmoothHistoryFreeHoleEndBank (M:=M) hs s U cut r a)
      (actualSmoothHistoryFreeHoleEndBank hs s V cut r a) agree where
  shape _ _:=Equiv.refl _
  sameLift _ _ _:=rfl
  sameReads _ _ _:=rfl
  sameWeight _ _ _:=rfl
  coefficient i j p hp:=by
    have hT:=actualOccupiedPaperTransportReads432 U V i.1
      (canonicalRoute (actualFreeEndLift s.L s.positive i p false))
      (actualReadFlatMapImp432 U V r hr _ hp)
    simp only [actualSmoothHistoryFreeHoleEndBank]
    rw [hT]

end
end Step17Source.Occupied.Marked
