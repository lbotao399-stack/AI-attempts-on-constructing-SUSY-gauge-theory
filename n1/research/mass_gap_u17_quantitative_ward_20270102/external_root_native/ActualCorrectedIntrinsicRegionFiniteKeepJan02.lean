import ActualExplicitMasterRegionChoicesJan02
import ActualExplicitFixedSymmetricRegionJan02
import ActualCorrectedStationaryColorProjectionJan02
import ActualOldHistoryBandCommonPathEnvelope432
import ActualCorrectedIntrinsicRegionWordKeyJan02

/-! Actual finite structural keep constructors for the physical
signed Fourier/power and stationary graph path grammar.
No coefficient-value filtering. Source only pending native
replay of the original research modules. -/
namespace Step17Source.Occupied.Marked
noncomputable section
open scoped BigOperators
open XuGap.ActualNativeCanonicalLiftPath851
open OriginalActualCompletePathMatrix948
variable {I J K Read:Type}

abbrev ActualIntrinsicPathKeepJan02
    (A:ActualCountableColorPath I J Read) :=
  ∀i j,Finset (A.Path i j)

namespace ActualIntrinsicPathKeepJan02

def zero : ActualIntrinsicPathKeepJan02
    (ActualCountableColorPath.zero : ActualCountableColorPath I J Read) :=
  fun _ _=>∅

def one [DecidableEq I] : ActualIntrinsicPathKeepJan02
    (ActualCountableColorPath.one : ActualCountableColorPath I I Read) :=
  fun _ _=>{()}

def add {A B:ActualCountableColorPath I J Read}
    (p:ActualIntrinsicPathKeepJan02 A)(q:ActualIntrinsicPathKeepJan02 B):
    ActualIntrinsicPathKeepJan02 (A.add B) := by
  classical
  exact fun i j=>(p i j).disjSum (q i j)

def scale {A:ActualCountableColorPath I J Read}
    (p:ActualIntrinsicPathKeepJan02 A)(c:ℂ):
    ActualIntrinsicPathKeepJan02 (A.scale c) :=p

def adj {A:ActualCountableColorPath I J Read}
    (p:ActualIntrinsicPathKeepJan02 A):ActualIntrinsicPathKeepJan02 A.adj :=
  fun j i=>p i j

def mul [Fintype J] {A:ActualCountableColorPath I J Read}
    {B:ActualCountableColorPath J K Read}
    (p:ActualIntrinsicPathKeepJan02 A)(q:ActualIntrinsicPathKeepJan02 B):
    ActualIntrinsicPathKeepJan02 (A.mul B) := by
  classical
  exact fun i k=>Finset.univ.sigma (fun j=>(p i j).product (q j k))

def pow [Fintype I][DecidableEq I] {A:ActualCountableColorPath I I Read}
    (p:ActualIntrinsicPathKeepJan02 A):
    (n:ℕ)→ActualIntrinsicPathKeepJan02 (A.pow n)
  | 0=>one
  | n+1=>mul p (pow p n)

def series {A:ℕ→ActualCountableColorPath I J Read}
    (p:∀n,ActualIntrinsicPathKeepJan02 (A n))(c:ℕ→ℂ)(d:ℕ):
    ActualIntrinsicPathKeepJan02 (ActualCountableColorPath.series c A) := by
  classical
  exact fun i j=>(Finset.range (d+1)).sigma (fun n=>p n i j)

def transport {A B:ActualCountableColorPath I J Read}
    (p:ActualIntrinsicPathKeepJan02 A)(u:ActualOldColorPathLiftIso432 A B):
    ActualIntrinsicPathKeepJan02 B :=
  fun i j=>(p i j).map (u.shape i j).toEmbedding

/-- Filter using the literal geometric path weight, whose
interpretation as exp(a*true full length) is separately the
original bank's actual source, with a>0. This is not a filter
on a numerical field coefficient or total displacement. -/
def lengthCut {A:ActualCountableColorPath I J Read}
    (p:ActualIntrinsicPathKeepJan02 A)(a:ℝ)(R:ℕ):
    ActualIntrinsicPathKeepJan02 A := by
  classical
  exact fun i j=>(p i j).filter (fun q=>A.weight i j q≤Real.exp (a*R))

theorem transport_mem {A B:ActualCountableColorPath I J Read}
    (p:ActualIntrinsicPathKeepJan02 A)(u:ActualOldColorPathLiftIso432 A B)
    (i:I)(j:J)(q:A.Path i j):
    u.shape i j q∈transport p u i j↔q∈p i j:=by
  simp [transport]

end ActualIntrinsicPathKeepJan02

/-- Actual full bounded lift box and all original 24 route
orders. Original boundedLiftVector is the tracked physical
Fourier finite roster encoder, not a shortest quotient lift. -/
def actualIntrinsicFourierKeepJan02 (R:ℕ):Finset ActualOccupiedFourierPath := by
  classical
  exact (Finset.univ:Finset ((Fin 4→Fin (2*R+1))×Equiv.Perm (Fin 4))).image
    (fun p=>(boundedLiftVector R p.1,p.2))

/-- Two actual grouped Fourier branch lifts and their
original intermediate spin; no collapse to total lift. -/
def actualIntrinsicFourierErrorKeepJan02 (R:ℕ):
    Finset (ActualOccupiedTwoBandPaths×Fin 4) := by
  classical
  exact ((actualIntrinsicFourierKeepJan02 R).product
    (actualIntrinsicFourierKeepJan02 R)).product Finset.univ

section SignedPhysical

variable {N:ℕ+}
open Step17Source.Occupied.HardTwo

def actualIntrinsicSpinRealityKeepJan02
    {A:ActualCountableColorPath (SpinSite N) (SpinSite N) Read}
    (p:ActualIntrinsicPathKeepJan02 A):
    ActualIntrinsicPathKeepJan02 (actualStationarySpinRealityImage A) := by
  classical
  exact fun i j=>Finset.univ.sigma (fun s=>Finset.univ.sigma
    (fun t=>p (i.1,s) (j.1,t)))

def actualIntrinsicSpinSpatialKeepJan02
    {A:ActualCountableColorPath (SpinSite N) (SpinSite N) Read}
    (p:ActualIntrinsicPathKeepJan02 A)
    (g:ActualStationaryHChannel)(t:Paper.Lattice N):
    ActualIntrinsicPathKeepJan02 (actualStationarySpinSpatialPush g t A) := by
  classical
  exact fun i j=>Finset.univ.sigma (fun s=>Finset.univ.sigma
    (fun u=>p (actualStationaryHSpatialInv g t i.1,s)
      (actualStationaryHSpatialInv g t j.1,u)))

variable (hs:List ActualSmoothOccupiedStep)(U:Paper.GaugeField N)
variable (cut:Paper.Lattice N)(η K a:ℝ)
variable (r:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(R d:ℕ)

def actualIntrinsicUnsymSignKeepJan02 :
    ActualIntrinsicPathKeepJan02 (actualOldHistoryUnsymSignBank432 hs U cut η K r stride a) :=
  let T : ActualIntrinsicPathKeepJan02
      (actualOldHistoryBandTransportBank432 hs U cut r stride a):=
    fun _ _=>actualIntrinsicFourierKeepJan02 R
  let E : ActualIntrinsicPathKeepJan02
      (actualOldHistoryBandErrorBank432 hs U cut η K r stride a):=
    fun _ _=>actualIntrinsicFourierErrorKeepJan02 R
  ActualIntrinsicPathKeepJan02.mul T
    (ActualIntrinsicPathKeepJan02.series (ActualIntrinsicPathKeepJan02.pow E) actualBandBinomialCoefficient d)

def actualIntrinsicAxisSignKeepJan02 :
    ActualIntrinsicPathKeepJan02 (actualOldHistoryAxisFullSignAverage432 hs U cut η K r stride a) := by
  classical
  exact fun i j=>Finset.univ.sigma (fun h=>
    actualIntrinsicSpinSpatialKeepJan02
      (actualIntrinsicUnsymSignKeepJan02 hs
        (actualStationaryHPullField h 0 U)
        (actualOldSignedPhysicalPulledCut432 h 0 cut) η K a
        (r∘actualStationaryHPositiveRead h 0) stride R d) h 0 i j)

def actualIntrinsicSymmetricSignKeepJan02 :
    ActualIntrinsicPathKeepJan02 (actualOldHistorySymmetricFullSign432 hs U cut η K r stride a) :=
  let A:=actualIntrinsicAxisSignKeepJan02 hs U cut η K a r stride R d
  let H:ActualIntrinsicPathKeepJan02 (actualOldHistoryHermitianFullSign432 hs U cut η K r stride a):=
    ActualIntrinsicPathKeepJan02.scale
      (ActualIntrinsicPathKeepJan02.add A (ActualIntrinsicPathKeepJan02.adj A)) (1/2)
  ActualIntrinsicPathKeepJan02.scale
    (ActualIntrinsicPathKeepJan02.add H (actualIntrinsicSpinRealityKeepJan02 H)) (1/2)

end SignedPhysical

section ActualGraph
open Step17Source.Occupied.HardTwo
open Step17Source.Occupied.ActualExplicitCanonicalStationaryBankJan02
open Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩

def actualIntrinsicGraphChannelKeepJan02
    {A:ActualCountableColorPath (SpinSite N) (SpinSite N) Read}
    (p:ActualIntrinsicPathKeepJan02 A)
    (g:ActualStationaryHChannel)(t:Paper.Lattice N):
    ActualIntrinsicPathKeepJan02 (actualStationaryGraphChannelPush g t A) := by
  unfold actualStationaryGraphChannelPush actualStationarySpinRealityAverage
  let Q:=ActualIntrinsicPathKeepJan02.scale
    (ActualIntrinsicPathKeepJan02.add p (actualIntrinsicSpinRealityKeepJan02 p)) (1/2)
  split
  · exact actualIntrinsicSpinSpatialKeepJan02 (ActualIntrinsicPathKeepJan02.scale (ActualIntrinsicPathKeepJan02.adj Q) (-1)) g t
  · exact actualIntrinsicSpinSpatialKeepJan02 Q g t

def actualIntrinsicExplicitDegreeKeepJan02 (k:ℕ)(B:PhysicalRawDegreeRow N k)
    (U:Paper.GaugeField N)(r:ActualStationaryLink N→List Read)
    (referenceCut currentCut:Paper.Lattice N)(stride:ℕ)(a:ℝ):
    ActualIntrinsicPathKeepJan02
      (actualExplicitCanonicalDegreeBank k B U r referenceCut currentCut stride a) := by
  classical
  intro i j
  change Finset (ExplicitMarkKey k i.1)
  exact Finset.univ

def actualIntrinsicExplicitAverageKeepJan02 (k:ℕ)(B:PhysicalRawDegreeRow N k)
    (U:Paper.GaugeField N)(r:ActualStationaryLink N→List Read)
    (referenceCut currentCut:Paper.Lattice N)(stride:ℕ)(a:ℝ):
    ActualIntrinsicPathKeepJan02
      (actualExplicitPhysicalGraphAverage k U r referenceCut currentCut stride a B) := by
  classical
  exact fun i j=>Finset.univ.sigma (fun t=>Finset.univ.sigma (fun h=>
    actualIntrinsicGraphChannelKeepJan02
      (actualIntrinsicExplicitDegreeKeepJan02 k B
        (actualStationaryHPullField h t U)
        (r∘actualStationaryHPositiveRead h t) referenceCut
        (actualOldSignedPhysicalPulledCut432 h t currentCut) stride a) h t i j))

def actualIntrinsicExplicitGraphKeepJan02 (G:ExplicitGraphState N)
    (U:Paper.GaugeField N)(r:ActualStationaryLink N→List Read)
    (cut:Paper.Lattice N)(stride:ℕ)(a:ℝ):
    ActualIntrinsicPathKeepJan02 (explicitGraphBank G U cut r stride a) := by
  cases G with
  | none=>exact ActualIntrinsicPathKeepJan02.zero
  | some g=>exact ActualIntrinsicPathKeepJan02.add
      (actualIntrinsicExplicitAverageKeepJan02 1 (actualRawGraphColorProjectFirstJan02 g.first) U r g.cut cut stride a)
      (actualIntrinsicExplicitAverageKeepJan02 2 (actualRawGraphColorProjectSecondJan02 g.second) U r g.cut cut stride a)

def actualIntrinsicIncomingGraphKeepJan02 (G:ExplicitGraphState N)
    (s:ActualSmoothOccupiedStep)
    (U:Paper.GaugeField N)(r:ActualStationaryLink N→List Read)
    (cut:Paper.Lattice N)(a:ℝ):
    ActualIntrinsicPathKeepJan02 (explicitIncomingBank G s U cut r a) :=
  let c:Paper.Lattice N:=fun _=>(((s.L-1)/2:ℕ):ZMod N.val)
  let p:=actualIntrinsicExplicitGraphKeepJan02 G (fun e=>U (e.1+c,e.2))
    (fun e=>r (e.1+c,e.2)) (cut-c) 1 a
  fun i j=>p (i.1-c,i.2) (j.1-c,j.2)

def actualIntrinsicStationaryCKeepJan02
    (G P:ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
    (g:ActualIntrinsicPathKeepJan02 G)(p:ActualIntrinsicPathKeepJan02 P):
    ActualIntrinsicPathKeepJan02 (actualColorStationaryC G P) :=
  ActualIntrinsicPathKeepJan02.mul
    (ActualIntrinsicPathKeepJan02.mul
      (ActualIntrinsicPathKeepJan02.add ActualIntrinsicPathKeepJan02.one
        (ActualIntrinsicPathKeepJan02.scale p (-1))) g) p

end ActualGraph

end
end Step17Source.Occupied.Marked

namespace Step17Source.Occupied.ExplicitCorrectedFixedSymmetricRegionJan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
open XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable {N M:ℕ+}{Read Key I:Type}{q:ℕ}
  [Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "FS"=>Slot N.val
variable [LinearOrder FS]
variable (T:ActualOldOrdinaryStationaryPhysicalTemplate N M Read Key I)
variable (prior:ExplicitGraphState N)
local notation "C"=>T.common
variable (Fmaster Vmaster:Paper.GaugeField N)
variable (regionOf:ActualMidStoredLink432 N→Option (Fin q))
variable (readF readVs query:(Paper.Lattice N×Fin 4)→List Read)
variable (j:Fin q)
local notation "k"=>j.val+1
local notation "U"=>actualHybridMidField432 Fmaster Vmaster regionOf k
local notation "r"=>actualOldHybridSignReadMap432 readF readVs query regionOf k
local notation "f"=>actualCenteredFineCut N C.spinStep.L C.cutF
local notation "SIGN"=>actualOldHistorySymLiteralCumulativeHybridSignBank432
  C.spinHs C.spinStep C.cutF Fmaster Vmaster regionOf k
  readF readVs query C.η C.K C.a
local notation "GRAPH"=>explicitHybridGraph T prior (fun (_:Unit)=>Fmaster)
  (fun (_:Unit)=>Vmaster) regionOf readF readVs query () k

/-- Actual real finite truncation level, one fixed pair of cutoffs
at this physical stage, not a region-wise selected label callback.
The final complete-length filter uses only immutable physical
path weights; its a>0 and genuine length formula are required.
The original genuine region hit remains the next structural filter. -/
def actualIntrinsicMasterRegionKeepJan02 (R d adDegree bareWordDegree numberTailDegree:ℕ)
    (guard:List Read):
    ActualExplicitMasterRegionKeepJan02 T prior Fmaster Vmaster regionOf readF readVs query j := by
  let F:=actualIntrinsicSymmetricSignKeepJan02 C.spinHs U f C.η C.K C.a r 1 R d
  let S:ActualIntrinsicPathKeepJan02 SIGN:=ActualIntrinsicPathKeepJan02.scale F (1/2)
  let P:ActualIntrinsicPathKeepJan02
      (actualOldHistorySymmetricProjectionBank432 C.spinHs U f C.η C.K r 1 C.a):=
    ActualIntrinsicPathKeepJan02.scale
      (ActualIntrinsicPathKeepJan02.add ActualIntrinsicPathKeepJan02.one F) (1/2)
  let G0:=actualIntrinsicIncomingGraphKeepJan02 prior C.spinStep U r f C.a
  let G1:ActualIntrinsicPathKeepJan02 GRAPH:=actualIntrinsicStationaryCKeepJan02 _ _ G0 P
  exact ⟨ActualIntrinsicPathKeepJan02.lengthCut S C.a R,
    ActualIntrinsicPathKeepJan02.lengthCut G1 C.a R,
    guard,adDegree,bareWordDegree,numberTailDegree⟩

end
end Step17Source.Occupied.ExplicitCorrectedFixedSymmetricRegionJan02
