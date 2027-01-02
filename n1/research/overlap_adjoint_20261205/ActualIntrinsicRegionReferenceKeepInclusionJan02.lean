import ActualIntrinsicStaticRegionGrammarJan02
import ActualIntrinsicKeepTransportInclusionJan02

/-! The actual local finite ORIGINAL sign/graph keep,
through the exact original local-to-reference lifted shape
iso, is contained in the actual same-stage unconditional
finite reference path grammar. No physical coefficient or
cutoff threshold comparison; local final length filter is
only a subset of the original complete finite stage keep. -/
namespace Step17Source.Occupied.ExplicitCorrectedFixedSymmetricRegionJan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
open XuGap.ActualFiniteSU2OverlapU01
open OriginalActualCompletePathMatrix948
noncomputable section
variable {N M:ℕ+}{Read Key I:Type}{q:ℕ}
 [Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "FS"=>Slot N.val
variable [LinearOrder FS]
variable (T:ActualOldOrdinaryStationaryPhysicalTemplate N M Read Key I)
variable (prior:ExplicitGraphState N)
local notation "C"=>T.common
local notation "f"=>actualCenteredFineCut N C.spinStep.L C.cutF
local notation "F0"=>(fun _=>1:Paper.GaugeField N)
local notation "R0"=>(fun _=>[]:(Paper.Lattice N×Fin 4)→List Read)
variable (R d:ℕ)

def actualIntrinsicReferenceSignKeepJan02:
    ActualIntrinsicPathKeepJan02 (actualIntrinsicRegionSignReferenceJan02 T):=
  ActualIntrinsicPathKeepJan02.scale
    (actualIntrinsicSymmetricSignKeepJan02 C.spinHs F0 f C.η C.K C.a R0 1 R d) (1/2)

def actualIntrinsicReferenceProjectionKeepJan02:
    ActualIntrinsicPathKeepJan02 (actualOldHistorySymmetricProjectionBank432 C.spinHs F0 f C.η C.K R0 1 C.a):=
  ActualIntrinsicPathKeepJan02.scale
    (ActualIntrinsicPathKeepJan02.add ActualIntrinsicPathKeepJan02.one
      (actualIntrinsicSymmetricSignKeepJan02 C.spinHs F0 f C.η C.K C.a R0 1 R d)) (1/2)

def actualIntrinsicReferenceGraphKeepJan02:
    ActualIntrinsicPathKeepJan02 (actualIntrinsicRegionGraphReferenceJan02 T prior):=
  actualIntrinsicStationaryCKeepJan02 _ _
    (actualIntrinsicIncomingGraphKeepJan02 prior C.spinStep F0 R0 f C.a)
    (actualIntrinsicReferenceProjectionKeepJan02 T R d)

variable (Fmaster Vmaster:Paper.GaugeField N)
variable (regionOf:ActualMidStoredLink432 N→Option (Fin q))
variable (readF readVs query:(Paper.Lattice N×Fin 4)→List Read)(j:Fin q)
local notation "k"=>j.val+1
local notation "U"=>actualHybridMidField432 Fmaster Vmaster regionOf k
local notation "r"=>actualOldHybridSignReadMap432 readF readVs query regionOf k
variable (ad bare tail:ℕ)(guard:List Read)
local notation "K"=>actualIntrinsicMasterRegionKeepJan02 T prior Fmaster Vmaster regionOf
  readF readVs query j R d ad bare tail guard
local notation "us"=>actualIntrinsicRegionSignReferenceIsoJan02 T Fmaster Vmaster
  regionOf readF readVs query j
local notation "ug"=>actualIntrinsicRegionGraphReferenceIsoJan02 T prior Fmaster Vmaster
  regionOf readF readVs query j

/-- Actual local kept half-sign paths enter the identical
finite original reference structural grammar through us. -/
theorem actualIntrinsicLocalSignKeepInReferenceJan02:
    actualIntrinsicKeepInJan02 us K.sKeep (actualIntrinsicReferenceSignKeepJan02 T R d):=by
  unfold actualIntrinsicMasterRegionKeepJan02 actualIntrinsicReferenceSignKeepJan02
    actualIntrinsicRegionSignReferenceIsoJan02
  apply ActualIntrinsicKeepInJan02.lengthCut
  exact actualIntrinsicHalfSignKeepInJan02 C.spinHs U F0 f C.η C.K C.a r R0 1 R d

/-- Actual prior finite explicit graph and projection
sources enter reference complete stationary graph keep;
original ordered product keeps shared primitive labels. -/
theorem actualIntrinsicLocalGraphKeepInReferenceJan02:
    actualIntrinsicKeepInJan02 ug K.gKeep (actualIntrinsicReferenceGraphKeepJan02 T prior R d):=by
  unfold actualIntrinsicMasterRegionKeepJan02 actualIntrinsicReferenceGraphKeepJan02
    actualIntrinsicReferenceProjectionKeepJan02 actualIntrinsicRegionGraphReferenceIsoJan02
  apply ActualIntrinsicKeepInJan02.lengthCut
  apply actualIntrinsicStationaryCKeepInJan02
  · exact actualIntrinsicIncomingGraphKeepInJan02 prior C.spinStep U F0 f r R0 C.a
  · exact actualIntrinsicProjectionKeepInJan02 C.spinHs U F0 f C.η C.K C.a r R0 1 R d

end
end Step17Source.Occupied.ExplicitCorrectedFixedSymmetricRegionJan02
