import ActualCorrectedBandPathEnvelopeJan02
import ActualOldColorPathLiftIso432

/-! Real typed envelope maps through variable numbered powers.
No definitional Path equality of powers with distinct banks.
Source-only pending native replay. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
noncomputable section
variable {N:ℕ+}{Read:Type}

def actualColorEnvelopeAbsIsoJan02 {I J:Type}
    {A B:ActualCountableColorPath I J Read}
    (u:ActualOldColorPathLiftIso432 A B):
    ActualOldColorPathLiftIso432 A B.labelledEntryAbsJan02 :=
  ⟨u.shape,u.lift⟩

def actualColorSpinSpatialLiftIsoJan02
    {A B:ActualCountableColorPath (SpinSite N) (SpinSite N) Read}
    (u:ActualOldColorPathLiftIso432 A B)
    (h:ActualStationaryHChannel)(t:Paper.Lattice N):
    ActualOldColorPathLiftIso432
      (actualStationarySpinSpatialPush h t A) (actualStationarySpinSpatialPush h t B) where
  shape i j:=Equiv.sigmaCongrRight (fun s=>Equiv.sigmaCongrRight (fun v=>
    u.shape (actualStationaryHSpatialInv h t i.1,s)
      (actualStationaryHSpatialInv h t j.1,v)))
  lift i j p:=congrArg (actualStationaryHLift h) (u.lift _ _ p.2.2)

def actualColorSpinRealityLiftIsoJan02
    {A B:ActualCountableColorPath (SpinSite N) (SpinSite N) Read}
    (u:ActualOldColorPathLiftIso432 A B):
    ActualOldColorPathLiftIso432
      (actualStationarySpinRealityImage A) (actualStationarySpinRealityImage B) where
  shape i j:=Equiv.sigmaCongrRight (fun s=>Equiv.sigmaCongrRight (fun v=>
    u.shape (i.1,s) (j.1,v)))
  lift i j p:=u.lift _ _ p.2.2

def actualColorSpinRealityAverageLiftIsoJan02
    {A B:ActualCountableColorPath (SpinSite N) (SpinSite N) Read}
    (u:ActualOldColorPathLiftIso432 A B):
    ActualOldColorPathLiftIso432
      (actualStationarySpinRealityAverage A) (actualStationarySpinRealityAverage B) :=
  (u.add (actualColorSpinRealityLiftIsoJan02 u)).scale (1/2) (1/2)

variable (hs:List ActualSmoothOccupiedStep)(U:Paper.GaugeField N)
variable (cut:Paper.Lattice N)(η K:ℝ)
variable (r:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ)

def actualHistoryUnsymSignEnvelopeIsoJan02 :
    ActualOldColorPathLiftIso432
      (actualOldHistoryUnsymSignBank432 hs U cut η K r stride a)
      (actualHistoryUnsymSignEntryEnvelopeJan02 hs U cut η K r stride a) :=
  let uT:ActualOldColorPathLiftIso432
      (actualOldHistoryBandTransportBank432 hs U cut r stride a)
      (actualHistoryBandTransportEntryEnvelopeJan02 hs U cut r stride a):=
    ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩
  let uE:ActualOldColorPathLiftIso432
      (actualOldHistoryBandErrorBank432 hs U cut η K r stride a)
      (actualHistoryBandErrorEntryEnvelopeJan02 hs U cut η K r stride a):=
    ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩
  uT.mul (ActualOldColorPathLiftIso432.series uE.pow
    actualBandBinomialCoefficient (fun n=>(‖actualBandBinomialCoefficient n‖:ℂ)))

def actualHistorySignedSignEnvelopeIsoJan02 (h:ActualStationaryHChannel):
    ActualOldColorPathLiftIso432
      (actualOldHistorySignedFullSignSummand432 hs U cut η K r stride a h)
      (actualHistorySignedSignEntryEnvelopeJan02 hs U cut η K r stride a h) :=
  let u:=actualHistoryUnsymSignEnvelopeIsoJan02 hs
    (actualStationaryHPullField h 0 U)
    (actualOldSignedPhysicalPulledCut432 h 0 cut) η K
    (r∘actualStationaryHPositiveRead h 0) stride a
  actualColorEnvelopeAbsIsoJan02
    ((actualColorSpinSpatialLiftIsoJan02 u h 0).scale
      (actualOldHistorySignedAxisParity432 h) (actualOldHistorySignedAxisParity432 h))

def actualHistoryAxisSignEnvelopeIsoJan02 :
    ActualOldColorPathLiftIso432
      (actualOldHistoryAxisFullSignAverage432 hs U cut η K r stride a)
      (actualHistoryAxisSignEntryEnvelopeJan02 hs U cut η K r stride a) where
  shape i j:=Equiv.sigmaCongrRight (fun h=>
    (actualHistorySignedSignEnvelopeIsoJan02 hs U cut η K r stride a h).shape i j)
  lift i j p:=(actualHistorySignedSignEnvelopeIsoJan02 hs U cut η K r stride a p.1).lift _ _ p.2

def actualHistorySymmetricSignEnvelopeIsoJan02 :
    ActualOldColorPathLiftIso432
      (actualOldHistorySymmetricFullSign432 hs U cut η K r stride a)
      (actualHistorySymmetricFullSignEntryEnvelopeJan02 hs U cut η K r stride a) :=
  let u:=actualHistoryAxisSignEnvelopeIsoJan02 hs U cut η K r stride a
  actualColorEnvelopeAbsIsoJan02
    (actualColorSpinRealityAverageLiftIsoJan02 ((u.add u.adj).scale (1/2) (1/2)))

def actualHistoryProjectionEnvelopeIsoJan02 :
    ActualOldColorPathLiftIso432
      (actualOldHistorySymmetricProjectionBank432 hs U cut η K r stride a)
      (actualHistoryProjectionEntryEnvelopeJan02 hs U cut η K r stride a) :=
  ((ActualOldColorPathLiftIso432.refl _).add
    (actualHistorySymmetricSignEnvelopeIsoJan02 hs U cut η K r stride a)).scale (1/2) (1/2)

def actualHistoryRegionSignEnvelopeIsoJan02 :
    ActualOldColorPathLiftIso432
      (actualOldHistorySymLiteralCumulativeSignPart432 hs U cut η K r stride a)
      (actualHistoryRegionSignEntryEnvelopeJan02 hs U cut η K r stride a) :=
  (actualHistorySymmetricSignEnvelopeIsoJan02 hs U cut η K r stride a).scale (1/2) (1/2)

/-- Original half-sign price uses the true typed recursive map.
No definitional equality of distinct numbered-power path types. -/
def actualHistoryRegionSignMasterPriceJan02(i j:SpinSite N)
    (p:(actualOldHistorySymLiteralCumulativeSignPart432 hs U cut η K r stride a).Path i j)
    (c d:Fin 3):ℝ :=
  ‖(actualHistoryRegionSignEntryEnvelopeJan02 hs U cut η K r stride a).coeff i j
    ((actualHistoryRegionSignEnvelopeIsoJan02 hs U cut η K r stride a).shape i j p) c d‖

end
end Step17Source.Occupied.Marked
