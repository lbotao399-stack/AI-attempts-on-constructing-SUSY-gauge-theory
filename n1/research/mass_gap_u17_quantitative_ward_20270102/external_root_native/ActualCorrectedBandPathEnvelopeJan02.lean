import ActualOldHistorySymmetricCumulativeHybridComparison432
import ActualOldHistoryPhysicalAPColorPrice432
import ActualOldHistoryBandCommonPathEnvelope432
import ActualOldHistorySymmetricPositiveFullSign432

/-! Source-only direct actual chart-independent coefficient
envelope bank of the SAME literal full sign path grammar.
Only coefficient blocks change to nonnegative prices; all
physical paths, lifts, read lists and weights remain.
Do not take norm of a numerical summed sign matrix. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open Matrix
open scoped BigOperators Matrix
namespace ActualCountableColorPath
variable {I J Read:Type}

/-- Entrywise price of one already labelled block, NOT of a
signed sum over distinct path labels. Same shape. -/
def labelledEntryAbsJan02 (A : ActualCountableColorPath I J Read) :
    ActualCountableColorPath I J Read :=
  {A with coeff:=fun i j p c d=>(‖A.coeff i j p c d‖:ℂ)}

theorem labelledEntryAbsShapeJan02(A : ActualCountableColorPath I J Read)(i:I)(j:J):
    A.labelledEntryAbsJan02.Path i j=A.Path i j := rfl
end ActualCountableColorPath

variable {N:ℕ+}{Read:Type}
variable (hs:List ActualSmoothOccupiedStep)(U:Paper.GaugeField N)
variable (cut:Paper.Lattice N)(η K:ℝ)
variable (r:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ)
local notation "T" => actualOldHistoryBandTransportBank432 hs U cut r stride a
local notation "E" => actualOldHistoryBandErrorBank432 hs U cut η K r stride a

/-- One actual fixed-history Fourier modulus, exact transported
stored endpoint and the true 24 ordered paths. AP modulus=1,
adjoint entry modulus≤1. No physical field coefficient used. -/
def actualHistoryBandTransportEntryEnvelopeJan02 :
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read :=
  {T with coeff:=fun i j p _ _=>
    if actualOccupiedPaperRouteEnd i.1 (actualOccupiedOrderedRoute p.1 p.2)=j.1
    then ((‖actualOldHistoryBandFourier432 hs p.1 i.2 j.2‖/24:ℝ):ℂ)
    else 0}

/-- Actual whole grouped radial cap, not absolute difference
of ungrouped transports. Both original route lists/length
and the actual intermediate spin p.2 retained. -/
def actualHistoryBandErrorEntryEnvelopeJan02 :
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read :=
  {E with coeff:=fun i j p _ _=>
    if actualOccupiedPaperRouteEnd i.1 (actualBandJoinedRoute p.1)=j.1
    then ((‖actualOldHistoryBandFourier432 hs p.1.1.1 i.2 p.2‖*
      ‖actualOldHistoryBandFourier432 hs p.1.2.1 p.2 j.2‖/(24:ℝ)^2*
      (2*K*η*(1+(actualBandJoinedRoute p.1).length:ℝ)^2):ℝ):ℂ)
    else 0}

local notation "Tprice" => actualHistoryBandTransportEntryEnvelopeJan02 hs U cut r stride a
local notation "Eprice" => actualHistoryBandErrorEntryEnvelopeJan02 hs U cut η K r stride a

/-- Literal same complete color multiplication, intermediate
site/spin labels and countable binomial power labels. Price
blocks are nonnegative real, so color contraction inside each
label is a positive matrix product, before absolute sum. -/
def actualHistoryUnsymSignEntryEnvelopeJan02 :
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read :=
  Tprice.mul (ActualCountableColorPath.series
    (fun k=>(‖actualBandBinomialCoefficient k‖:ℂ)) Eprice.pow)

/-- One original signed spatial channel, with the actual
internal endpoint spin pair. The original parity has unit
modulus; retain the true spin matrix factor label then take
its entrywise modulus (not a sum over different h). -/
def actualHistorySignedSignEntryEnvelopeJan02 (h:ActualStationaryHChannel):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read :=
  let t:Paper.Lattice N:=0
  let P:=actualHistoryUnsymSignEntryEnvelopeJan02 hs
    (actualStationaryHPullField h t U)
    (actualOldSignedPhysicalPulledCut432 h t cut) η K
    (r∘actualStationaryHPositiveRead h t) stride a
  ((actualStationarySpinSpatialPush h t P).scale
    (actualOldHistorySignedAxisParity432 h)).labelledEntryAbsJan02

def actualHistoryAxisSignEntryEnvelopeJan02 :
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read :=
  let A:=actualHistorySignedSignEntryEnvelopeJan02 hs U cut η K r stride a
  {Path i j:=Σ h:ActualStationaryHChannel,(A h).Path i j
   coeff i j p:=(1/(Fintype.card ActualStationaryHChannel:ℂ)) •
      (A p.1).coeff i j p.2
   lift i j p:=(A p.1).lift i j p.2
   reads i j p:=(A p.1).reads i j p.2
   weight i j p:=(A p.1).weight i j p.2
   weight_nonneg i j p:=(A p.1).weight_nonneg i j p.2}

def actualHistorySymmetricFullSignEntryEnvelopeJan02 :
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read :=
  let A:=actualHistoryAxisSignEntryEnvelopeJan02 hs U cut η K r stride a
  let H:=(A.add A.adj).scale (1/2)
  (actualStationarySpinRealityAverage H).labelledEntryAbsJan02

/-- Regional P−1/2 is the nonidentity half sign, not the
entire projection or a second identity path. -/
def actualHistoryRegionSignEntryEnvelopeJan02 :
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read :=
  (actualHistorySymmetricFullSignEntryEnvelopeJan02 hs U cut η K r stride a).scale (1/2)

def actualHistoryProjectionEntryEnvelopeJan02 :
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read :=
  (ActualCountableColorPath.one.add
    (actualHistorySymmetricFullSignEntryEnvelopeJan02 hs U cut η K r stride a)).scale (1/2)

theorem actualHistoryRegionSignEnvelopeShapeJan02 (i j:SpinSite N):
    (actualHistoryRegionSignEntryEnvelopeJan02 hs U cut η K r stride a).Path i j =
    (actualOldHistorySymLiteralCumulativeSignPart432 hs U cut η K r stride a).Path i j := rfl

theorem actualHistoryProjectionEnvelopeShapeJan02 (i j:SpinSite N):
    (actualHistoryProjectionEntryEnvelopeJan02 hs U cut η K r stride a).Path i j =
    (actualOldHistorySymmetricProjectionBank432 hs U cut η K r stride a).Path i j := rfl

/-- Exact finite kept master label price for the actual half
sign, with the same centered slot/color map and keep as the
physical resolved bank. Its path type is literally the old
one, via the shape theorem above. -/
def actualHistoryRegionSignMasterPriceJan02(i j:SpinSite N)
    (p:(actualOldHistorySymLiteralCumulativeSignPart432 hs U cut η K r stride a).Path i j)
    (c d:Fin 3):ℝ :=
  ‖(actualHistoryRegionSignEntryEnvelopeJan02 hs U cut η K r stride a).coeff i j p c d‖

end Step17Source.Occupied.Marked
