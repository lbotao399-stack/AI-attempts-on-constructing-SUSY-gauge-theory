import ActualOldHistorySymmetricPhysicalBandLiftIso432
import ActualOldHistoryPrimitiveBorelCertificate432
import Paper.Functional

/-! Original final full-kernel symmetry-average fixed-label
Borel certificate: same actual g tag, finite spin endpoint
indices, transformed cut and stored reads, literal Hermitian
and charge-real average. No signed tsum measurability inferred. -/
namespace Step17Source.Occupied.Marked
open MeasureTheory Matrix
open scoped BigOperators Matrix
noncomputable section
variable {N:ℕ+}{Z Read:Type*}[MeasurableSpace Z]

namespace ActualOldFixedPathBorel432
def spinSpatial (A:ActualOldFixedPathBorel432 Z (SpinSite N) (SpinSite N) Read)
    (h:ActualStationaryHChannel)(t:Paper.Lattice N):
    ActualOldFixedPathBorel432 Z (SpinSite N) (SpinSite N) Read where
  Path i j:=Σ s:Fin 4,Σ v:Fin 4,A.Path (actualStationaryHSpatialInv h t i.1,s)
    (actualStationaryHSpatialInv h t j.1,v)
  coeff z:=(actualStationarySpinSpatialPush h t (A.bank z)).coeff
  lift i j p:=actualStationaryHLift h (A.lift (actualStationaryHSpatialInv h t i.1,p.1)
    (actualStationaryHSpatialInv h t j.1,p.2.1) p.2.2)
  reads z:=(actualStationarySpinSpatialPush h t (A.bank z)).reads
  weight z:=(actualStationarySpinSpatialPush h t (A.bank z)).weight
  weight_nonneg z:=(actualStationarySpinSpatialPush h t (A.bank z)).weight_nonneg
  measurableCoeff i j p c d:=by
    simp only [actualStationarySpinSpatialPush,bank,Matrix.smul_apply,smul_eq_mul]
    exact measurable_const.mul (A.measurableCoeff _ _ p.2.2 c d)

def spinRealityImage (A:ActualOldFixedPathBorel432 Z (SpinSite N) (SpinSite N) Read):
    ActualOldFixedPathBorel432 Z (SpinSite N) (SpinSite N) Read where
  Path i j:=Σ s:Fin 4,Σ t:Fin 4,A.Path (i.1,s) (j.1,t)
  coeff z:=(actualStationarySpinRealityImage (A.bank z)).coeff
  lift i j p:=A.lift (i.1,p.1) (j.1,p.2.1) p.2.2
  reads z:=(actualStationarySpinRealityImage (A.bank z)).reads
  weight z:=(actualStationarySpinRealityImage (A.bank z)).weight
  weight_nonneg z:=(actualStationarySpinRealityImage (A.bank z)).weight_nonneg
  measurableCoeff i j p c d:=by
    simp only [actualStationarySpinRealityImage,bank,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply]
    exact measurable_const.mul ((A.measurableCoeff _ _ p.2.2 c d).star)

def spinRealityAverage (A:ActualOldFixedPathBorel432 Z (SpinSite N) (SpinSite N) Read):
    ActualOldFixedPathBorel432 Z (SpinSite N) (SpinSite N) Read:=
  scale (fun _=>1/2) measurable_const (A.add A.spinRealityImage)

theorem spinSpatial_bank (A:ActualOldFixedPathBorel432 Z (SpinSite N) (SpinSite N) Read)
    (h:ActualStationaryHChannel)(t:Paper.Lattice N)(z:Z):
    (A.spinSpatial h t).bank z=actualStationarySpinSpatialPush h t (A.bank z):=rfl
theorem spinRealityImage_bank (A:ActualOldFixedPathBorel432 Z (SpinSite N) (SpinSite N) Read)(z:Z):
    A.spinRealityImage.bank z=actualStationarySpinRealityImage (A.bank z):=rfl
theorem spinRealityAverage_bank (A:ActualOldFixedPathBorel432 Z (SpinSite N) (SpinSite N) Read)(z:Z):
    A.spinRealityAverage.bank z=actualStationarySpinRealityAverage (A.bank z):=rfl
end ActualOldFixedPathBorel432

variable (U:Z→Paper.GaugeField N)(hU:∀e,Measurable (fun z=>U z e))
variable (hs:List ActualSmoothOccupiedStep)(cut:Paper.Lattice N)(η K:ℝ)
variable (r:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ)(z0:Z)
open ActualOldFixedPathBorel432

theorem actualOldHistorySignedPullFieldBorel432(h:ActualStationaryHChannel)(t:Paper.Lattice N)
    (e:Paper.Lattice N×Fin 4):
    Measurable (fun z=>actualStationaryHPullField h t (U z) e):=by
  unfold actualStationaryHPullField
  split
  · exact hU _
  · exact (hU _).inv

def actualOldHistoryUnsymSignBorel432:
    ActualOldFixedPathBorel432 Z (SpinSite N) (SpinSite N) Read:=
  let A:=actualOldHistoryTransportBorel432 U hU hs cut r stride a z0
  let E:=actualOldHistoryErrorBorel432 U hU hs cut r stride a η K z0
  A.mul (series (fun n _=>actualBandBinomialCoefficient n)
    (fun _=>measurable_const) (pow E))

def actualOldHistorySignedFullSignSummandBorel432(h:ActualStationaryHChannel):
    ActualOldFixedPathBorel432 Z (SpinSite N) (SpinSite N) Read:=
  let t:Paper.Lattice N:=0
  let A:=actualOldHistoryUnsymSignBorel432
    (fun z=>actualStationaryHPullField h t (U z))
    (actualOldHistorySignedPullFieldBorel432 U hU h t) hs
    (actualOldSignedPhysicalPulledCut432 h t cut) η K
    (r∘actualStationaryHPositiveRead h t) stride a z0
  scale (fun _=>actualOldHistorySignedAxisParity432 h) measurable_const (A.spinSpatial h t)

def actualOldHistoryAxisFullSignAverageBorel432:
    ActualOldFixedPathBorel432 Z (SpinSite N) (SpinSite N) Read:=
  let A:=actualOldHistorySignedFullSignSummandBorel432 U hU hs cut η K r stride a z0
  { Path i j:=Σh:ActualStationaryHChannel,(A h).Path i j
    coeff z i j p:=(1/(Fintype.card ActualStationaryHChannel:ℂ)) •
      (A p.1).coeff z i j p.2
    lift i j p:=(A p.1).lift i j p.2
    reads z i j p:=(A p.1).reads z i j p.2
    weight z i j p:=(A p.1).weight z i j p.2
    weight_nonneg z i j p:=(A p.1).weight_nonneg z i j p.2
    measurableCoeff i j p c d:=by
      simp only [Matrix.smul_apply,smul_eq_mul]
      exact measurable_const.mul ((A p.1).measurableCoeff i j p.2 c d) }

def actualOldHistorySymmetricProjectionBorel432:
    ActualOldFixedPathBorel432 Z (SpinSite N) (SpinSite N) Read:=
  let A:=actualOldHistoryAxisFullSignAverageBorel432 U hU hs cut η K r stride a z0
  let B:=scale (fun _=>1/2) measurable_const (A.add A.adj)
  scale (fun _=>1/2) measurable_const
    ((constant ActualCountableColorPath.one).add B.spinRealityAverage)

theorem actualOldHistoryUnsymSignBorelBank432(z:Z):
    (actualOldHistoryUnsymSignBorel432 U hU hs cut η K r stride a z0).bank z=
      actualOldHistoryUnsymSignBank432 hs (U z) cut η K r stride a:=by
  simp [actualOldHistoryUnsymSignBorel432,actualOldHistoryUnsymSignBank432,
    actualOldHistoryTransportBorel432,actualOldHistoryErrorBorel432,bank,pow_bank]

theorem actualOldHistorySignedFullSignSummandBorelBank432(h:ActualStationaryHChannel)(z:Z):
    (actualOldHistorySignedFullSignSummandBorel432 U hU hs cut η K r stride a z0 h).bank z=
      actualOldHistorySignedFullSignSummand432 hs (U z) cut η K r stride a h:=by
  simp only [actualOldHistorySignedFullSignSummandBorel432,actualOldHistorySignedFullSignSummand432,
    scale_bank,spinSpatial_bank,actualOldHistoryUnsymSignBorelBank432]

theorem actualOldHistoryAxisFullSignAverageBorelBank432(z:Z):
    (actualOldHistoryAxisFullSignAverageBorel432 U hU hs cut η K r stride a z0).bank z=
      actualOldHistoryAxisFullSignAverage432 hs (U z) cut η K r stride a:=by
  ext <;> simp [actualOldHistoryAxisFullSignAverageBorel432,actualOldHistoryAxisFullSignAverage432,
    bank,actualOldHistorySignedFullSignSummandBorelBank432]

theorem actualOldHistorySymmetricProjectionBorelBank432(z:Z):
    (actualOldHistorySymmetricProjectionBorel432 U hU hs cut η K r stride a z0).bank z=
      actualOldHistorySymmetricProjectionBank432 hs (U z) cut η K r stride a:=by
  simp only [actualOldHistorySymmetricProjectionBorel432,actualOldHistorySymmetricProjectionBank432,
    actualOldHistorySymmetricFullSign432,actualOldHistoryHermitianFullSign432,scale_bank,add_bank,adj_bank,
    const_bank,spinRealityAverage_bank,actualOldHistoryAxisFullSignAverageBorelBank432]

/-- Old primitive-certificate argument order, with new actual
final symmetry source. It is used by the unchanged rectangular
Borel path grammar consumers. -/
def actualOldHistorySymProjectionBorel432
    (U:Z→Paper.GaugeField N)(hU:∀e,Measurable (fun z=>U z e))
    (hs:List ActualSmoothOccupiedStep)(cut:Paper.Lattice N)
    (r:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a η K:ℝ)(z0:Z):
    ActualOldFixedPathBorel432 Z (SpinSite N) (SpinSite N) Read:=
  actualOldHistorySymmetricProjectionBorel432 U hU hs cut η K r stride a z0

theorem actualOldHistorySymProjectionBorelBank432
    (U:Z→Paper.GaugeField N)(hU:∀e,Measurable (fun z=>U z e))
    (hs:List ActualSmoothOccupiedStep)(cut:Paper.Lattice N)
    (r:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a η K:ℝ)(z0 z:Z):
    (actualOldHistorySymProjectionBorel432 U hU hs cut r stride a η K z0).bank z=
      actualOldHistorySymmetricProjectionBank432 hs (U z) cut η K r stride a:=
  actualOldHistorySymmetricProjectionBorelBank432 U hU hs cut η K r stride a z0 z

def actualOldHistorySymmetricFullSignBorel432:
    ActualOldFixedPathBorel432 Z (SpinSite N) (SpinSite N) Read:=
  let A:=actualOldHistoryAxisFullSignAverageBorel432 U hU hs cut η K r stride a z0
  (scale (fun _=>1/2) measurable_const (A.add A.adj)).spinRealityAverage

theorem actualOldHistorySymmetricFullSignBorelBank432(z:Z):
    (actualOldHistorySymmetricFullSignBorel432 U hU hs cut η K r stride a z0).bank z=
      actualOldHistorySymmetricFullSign432 hs (U z) cut η K r stride a:=by
  simp only [actualOldHistorySymmetricFullSignBorel432,actualOldHistorySymmetricFullSign432,
    actualOldHistoryHermitianFullSign432,spinRealityAverage_bank,scale_bank,add_bank,adj_bank,
    actualOldHistoryAxisFullSignAverageBorelBank432]

end
end Step17Source.Occupied.Marked
