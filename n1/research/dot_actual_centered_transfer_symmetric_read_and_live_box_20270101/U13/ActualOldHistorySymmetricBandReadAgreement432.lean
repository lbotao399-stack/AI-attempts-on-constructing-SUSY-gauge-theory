import ActualOldHistorySymmetricPhysicalBand432
import ActualOldHistoryLiteralPrimitiveReadAgreement432

/-! Literal read equality of the chosen original final-kernel
symmetry extension before sums. Each transformed read is a
physical original stored link (negative predecessor once).
All finite endpoint spin labels, h, Hermitian reverse and
reality-image labels are retained. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open ActualCountablePathReadAgreement432
noncomputable section
variable {N:ℕ+}{Read:Type}{agree:Read→Prop}
variable {A B:ActualCountableColorPath (SpinSite N) (SpinSite N) Read}

def actualOldSpinSpatialReadAgreement432
    (H:ActualCountablePathReadAgreement432 A B agree)
    (h:ActualStationaryHChannel)(t:Paper.Lattice N):
    ActualCountablePathReadAgreement432
      (actualStationarySpinSpatialPush h t A)
      (actualStationarySpinSpatialPush h t B) agree where
  shape i j:=Equiv.sigmaCongrRight (fun s=>Equiv.sigmaCongrRight (fun u=>
    H.shape (actualStationaryHSpatialInv h t i.1,s)
      (actualStationaryHSpatialInv h t j.1,u)))
  sameLift i j p:=congrArg (actualStationaryHLift h) (H.sameLift _ _ p.2.2)
  sameReads i j p:=H.sameReads _ _ p.2.2
  sameWeight i j p:=H.sameWeight _ _ p.2.2
  coefficient i j p hp:=by
    apply congrArg (_ • ·)
    exact H.coefficient _ _ p.2.2 hp

def actualOldSpinRealityImageReadAgreement432
    (H:ActualCountablePathReadAgreement432 A B agree):
    ActualCountablePathReadAgreement432
      (actualStationarySpinRealityImage A) (actualStationarySpinRealityImage B) agree where
  shape i j:=Equiv.sigmaCongrRight (fun s=>Equiv.sigmaCongrRight (fun u=>
    H.shape (i.1,s) (j.1,u)))
  sameLift i j p:=H.sameLift _ _ p.2.2
  sameReads i j p:=H.sameReads _ _ p.2.2
  sameWeight i j p:=H.sameWeight _ _ p.2.2
  coefficient i j p hp:=by
    apply congrArg (_ • ·)
    exact congrArg (fun D=>D.map (starRingEnd ℂ)) (H.coefficient _ _ p.2.2 hp)

def actualOldSpinRealityAverageReadAgreement432
    (H:ActualCountablePathReadAgreement432 A B agree):
    ActualCountablePathReadAgreement432
      (actualStationarySpinRealityAverage A) (actualStationarySpinRealityAverage B) agree:=
  (H.add (actualOldSpinRealityImageReadAgreement432 H)).scale (1/2)

variable (U V:Paper.GaugeField N)(cut:Paper.Lattice N)
variable (r:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ)
variable (hr:∀e,(∀b∈r e,agree b)→U e=V e)
variable (hs:List ActualSmoothOccupiedStep)(η K:ℝ)

theorem actualOldPhysicalPulledReadAgreement432(h:ActualStationaryHChannel)(t:Paper.Lattice N):
    ∀e,(∀b∈(r∘actualStationaryHPositiveRead h t) e,agree b)→
      actualStationaryHPullField h t U e=actualStationaryHPullField h t V e:=by
  intro e he
  have eq:=hr (actualStationaryHPositiveRead h t e) he
  simp [actualStationaryHPullField,eq]

def actualOldHistorySignedFullSignReadAgreement432(h:ActualStationaryHChannel):
    ActualCountablePathReadAgreement432
      (actualOldHistorySignedFullSignSummand432 hs U cut η K r stride a h)
      (actualOldHistorySignedFullSignSummand432 hs V cut η K r stride a h) agree:=
  let t:Paper.Lattice N:=0
  let U':=actualStationaryHPullField h t U
  let V':=actualStationaryHPullField h t V
  let cut':=actualOldSignedPhysicalPulledCut432 h t cut
  let r':=r∘actualStationaryHPositiveRead h t
  let h':=actualOldPhysicalPulledReadAgreement432 U V r hr h t
  let A:=actualOldHistoryLiteralBandTransportAgreement432 U' V' cut' r' stride a h' hs
  let E:=actualOldHistoryLiteralBandErrorAgreement432 U' V' cut' r' stride a h' hs η K
  (actualOldSpinSpatialReadAgreement432
    (A.mul (series actualBandBinomialCoefficient (fun j=>E.pow j))) h t).scale
      (actualOldHistorySignedAxisParity432 h)

def actualOldHistoryAxisFullSignReadAgreement432:
    ActualCountablePathReadAgreement432
      (actualOldHistoryAxisFullSignAverage432 hs U cut η K r stride a)
      (actualOldHistoryAxisFullSignAverage432 hs V cut η K r stride a) agree where
  shape i j:=Equiv.sigmaCongrRight (fun h=>
    (actualOldHistorySignedFullSignReadAgreement432 U V cut r stride a hr hs η K h).shape i j)
  sameLift i j p:=(actualOldHistorySignedFullSignReadAgreement432 U V cut r stride a hr hs η K p.1).sameLift i j p.2
  sameReads i j p:=(actualOldHistorySignedFullSignReadAgreement432 U V cut r stride a hr hs η K p.1).sameReads i j p.2
  sameWeight i j p:=(actualOldHistorySignedFullSignReadAgreement432 U V cut r stride a hr hs η K p.1).sameWeight i j p.2
  coefficient i j p hp:=congrArg (_ • ·)
    ((actualOldHistorySignedFullSignReadAgreement432 U V cut r stride a hr hs η K p.1).coefficient i j p.2 hp)

def actualOldHistorySymmetricFullSignReadAgreement432:
    ActualCountablePathReadAgreement432
      (actualOldHistorySymmetricFullSign432 hs U cut η K r stride a)
      (actualOldHistorySymmetricFullSign432 hs V cut η K r stride a) agree:=
  let H:=actualOldHistoryAxisFullSignReadAgreement432 U V cut r stride a hr hs η K
  actualOldSpinRealityAverageReadAgreement432 ((H.add H.adj).scale (1/2))

def actualOldHistorySymmetricProjectionReadAgreement432:
    ActualCountablePathReadAgreement432
      (actualOldHistorySymmetricProjectionBank432 hs U cut η K r stride a)
      (actualOldHistorySymmetricProjectionBank432 hs V cut η K r stride a) agree:=
  ((refl ActualCountableColorPath.one).add
    (actualOldHistorySymmetricFullSignReadAgreement432 U V cut r stride a hr hs η K)).scale (1/2)

end
end Step17Source.Occupied.Marked
