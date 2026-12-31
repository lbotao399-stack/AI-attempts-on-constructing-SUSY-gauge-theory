import ActualOldHistorySymmetricPhysicalBand432
import ActualOldColorPathLiftIso432

/-! Every actual new full-sign averaging branch has the same
explicit path/lift bijection across held physical fields.
Group tag and both endpoint spin indices are retained;
Hermitian branch reverses endpoint lift, realForm branch
keeps it. No rfl through differing numerical power banks. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix
noncomputable section
variable {N:ℕ+}{Read:Type}
namespace ActualOldColorPathLiftIso432
def spinSpatial {A B:ActualCountableColorPath (SpinSite N) (SpinSite N) Read}
    (u:ActualOldColorPathLiftIso432 A B)(h:ActualStationaryHChannel)(t:Paper.Lattice N):
    ActualOldColorPathLiftIso432 (actualStationarySpinSpatialPush h t A)
      (actualStationarySpinSpatialPush h t B) where
  shape i j:=Equiv.sigmaCongrRight fun s=>Equiv.sigmaCongrRight fun v=>
    u.shape (actualStationaryHSpatialInv h t i.1,s)
      (actualStationaryHSpatialInv h t j.1,v)
  lift i j p:=congrArg (actualStationaryHLift h)
    (u.lift (actualStationaryHSpatialInv h t i.1,p.1)
      (actualStationaryHSpatialInv h t j.1,p.2.1) p.2.2)

def spinRealityImage {A B:ActualCountableColorPath (SpinSite N) (SpinSite N) Read}
    (u:ActualOldColorPathLiftIso432 A B):
    ActualOldColorPathLiftIso432 (actualStationarySpinRealityImage A)
      (actualStationarySpinRealityImage B) where
  shape i j:=Equiv.sigmaCongrRight fun s=>Equiv.sigmaCongrRight fun t=>u.shape (i.1,s) (j.1,t)
  lift i j p:=u.lift (i.1,p.1) (j.1,p.2.1) p.2.2

def spinRealityAverage {A B:ActualCountableColorPath (SpinSite N) (SpinSite N) Read}
    (u:ActualOldColorPathLiftIso432 A B):
    ActualOldColorPathLiftIso432 (actualStationarySpinRealityAverage A)
      (actualStationarySpinRealityAverage B):=
  (u.add u.spinRealityImage).scale (1/2) (1/2)
end ActualOldColorPathLiftIso432

variable (hs:List ActualSmoothOccupiedStep)(U V:Paper.GaugeField N)
variable (cut:Paper.Lattice N)(η K a:ℝ)(rU rV:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)

def actualOldHistoryUnsymSignIso432:
    ActualOldColorPathLiftIso432
      (actualOldHistoryUnsymSignBank432 hs U cut η K rU stride a)
      (actualOldHistoryUnsymSignBank432 hs V cut η K rV stride a):=
  let T:ActualOldColorPathLiftIso432
      (actualOldHistoryBandTransportBank432 hs U cut rU stride a)
      (actualOldHistoryBandTransportBank432 hs V cut rV stride a):=
    ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩
  let E:ActualOldColorPathLiftIso432
      (actualOldHistoryBandErrorBank432 hs U cut η K rU stride a)
      (actualOldHistoryBandErrorBank432 hs V cut η K rV stride a):=
    ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩
  T.mul (ActualOldColorPathLiftIso432.series E.pow actualBandBinomialCoefficient actualBandBinomialCoefficient)

def actualOldHistorySignedFullSignSummandIso432(h:ActualStationaryHChannel):
    ActualOldColorPathLiftIso432
      (actualOldHistorySignedFullSignSummand432 hs U cut η K rU stride a h)
      (actualOldHistorySignedFullSignSummand432 hs V cut η K rV stride a h):=
  let t:Paper.Lattice N:=0
  let u:=actualOldHistoryUnsymSignIso432 hs
    (actualStationaryHPullField h t U) (actualStationaryHPullField h t V)
    (actualOldSignedPhysicalPulledCut432 h t cut) η K a
    (rU∘actualStationaryHPositiveRead h t) (rV∘actualStationaryHPositiveRead h t) stride
  (u.spinSpatial h t).scale (actualOldHistorySignedAxisParity432 h) (actualOldHistorySignedAxisParity432 h)

def actualOldHistoryAxisFullSignAverageIso432:
    ActualOldColorPathLiftIso432
      (actualOldHistoryAxisFullSignAverage432 hs U cut η K rU stride a)
      (actualOldHistoryAxisFullSignAverage432 hs V cut η K rV stride a) where
  shape i j:=Equiv.sigmaCongrRight fun h=>
    (actualOldHistorySignedFullSignSummandIso432 hs U V cut η K a rU rV stride h).shape i j
  lift i j p:=(actualOldHistorySignedFullSignSummandIso432 hs U V cut η K a rU rV stride p.1).lift i j p.2

def actualOldHistorySymmetricFullSignIso432:
    ActualOldColorPathLiftIso432
      (actualOldHistorySymmetricFullSign432 hs U cut η K rU stride a)
      (actualOldHistorySymmetricFullSign432 hs V cut η K rV stride a):=
  let u:=actualOldHistoryAxisFullSignAverageIso432 hs U V cut η K a rU rV stride
  ((u.add u.adj).scale (1/2) (1/2)).spinRealityAverage

def actualOldHistorySymmetricProjectionIso432:
    ActualOldColorPathLiftIso432
      (actualOldHistorySymmetricProjectionBank432 hs U cut η K rU stride a)
      (actualOldHistorySymmetricProjectionBank432 hs V cut η K rV stride a):=
  let u:=actualOldHistoryAxisFullSignAverageIso432 hs U V cut η K a rU rV stride
  let uh:=(u.add u.adj).scale (1/2) (1/2)
  ((ActualOldColorPathLiftIso432.refl _).add uh.spinRealityAverage).scale (1/2) (1/2)

end
end Step17Source.Occupied.Marked
