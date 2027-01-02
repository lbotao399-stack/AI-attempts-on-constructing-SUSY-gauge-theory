import ActualFirstMixedRawCompulsory432
import ActualFirstMixedStartupDifference432
import B7ActualOldStartupRepairedReferenceWick432
import ActualOldStartupReferenceChosenAssignment432
import B7ActualOrdinaryNativeComparisonWordAuthorSlot432
import Step05ActualFirstOriginalRepairHeldBankBinding432
import Paper.Functional

/-! True mixed first same-level startup K. Raw 2N physical
owner/exponent/cutoff, retained N occupied spin and same
actual raw fine repaired reference from held chart. Source
candidate; no independent repair, new fit or physical gap. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open Paper.ActualAuthorGeneratedExteriorRead432
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualRepairRectCuts432
  XuGap.ActualRepairInstructionOrbit851 XuGap.ActualRepairReferenceCell851
  XuGap.ActualRepairReferenceSchedule851
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open scoped Classical BigOperators
variable {N M:ℕ+}{I R:Type}[Fintype I][DecidableEq I][Nonempty I][Fintype R]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
local instance (k:ℕ):DecidableEq (RecordDisplacement k):=Classical.decEq _
local instance : NeZero (384*(N*2).val):=⟨by have hh:0<(N*2).val:=by positivity;omega⟩
variable [LinearOrder (SignedSlot (XuGap.ActualFiniteSU2OverlapU01.Slot N.val))]
variable (A:ActualFirstHeldPhysicalCoordinates N I R)
variable (cutN:Paper.Lattice N)
variable (HF:ℕ)
variable (ξF:DisplacementFields (n:=(N*2).val) (384*(1000*HF))×ScaledMarks (N*2).val PhysicalSignedTagGroup)
variable (cubesF:Finset (PeriodicRect432 (N*2).val HF))
variable (GF:ActualPeriodicStratificationReceipt432 (1000*HF) ξF cubesF)
local notation "CF" => actualPeriodicCellComplex432 (1000*HF) ξF cubesF GF
variable (gf:Site (N*2).val→SU2)(aF:ℝ)(RF:ℕ→ℝ)(netF:Finset SU2)
variable (guardsVs:(Paper.Lattice N×Fin 4)→List (ActualOutputDecoratedRead N M))
variable (z:A.used→ℝ)

/-- Same actual raw fine generated reference instructions,
never raw X clipping. Its actual induced Vstar is the
literal ordered hard two-child map. -/
def actualFirstMixedKRepairedFine432:Config (N*2).val:=
  actualOccupiedReferenceField (A.rawNative z) gf CF aF
    (actualFirstLiteralFitF432 A HF ξF cubesF GF gf aF RF netF z)

def actualFirstMixedKRetainedReference432:Config N.val:=
  sourceConfig N cutN (Paper.fermionLinks
    (actualNativeFieldToPaper (N*2) A.cut
      (actualFirstMixedKRepairedFine432 A HF ξF cubesF GF gf aF RF netF z)))

/-- Same original literal repaired constant chiral and J
banks, bare overlap P* on retained N, Pc=1-P*. Exact
complete read callback from original actual first held
repair binding: both hard halves, all instruction/closure
and actual guard reads. -/
def actualFirstMixedKCountableReference432(rate:ℝ):
    ActualOldStartupCountableWick432 (N:=N)(Read:=ActualOutputDecoratedRead N M):=
  actualOldStartupCountableWick432
    (actualFirstMixedKRetainedReference432 A cutN HF ξF cubesF GF gf aF RF netF z)
    cutN (actualFirstLiteralVstarReadMap432 HF CF A.cut guardsVs) rate

variable (rate:ℝ)
variable (keep:ActualOldStartupKeep432
  (actualFirstMixedKCountableReference432 A cutN HF ξF cubesF GF gf aF RF netF guardsVs z rate))

def actualFirstMixedKResolvedReference432:
    ActualOldStartupReferenceWick432 (N:=N)(Read:=ActualOutputDecoratedRead N M):=
  actualOldStartupResolveReference432 cutN _ keep

/-- Physical signed coordinate reindex only, before whole
exterior word. Native site to Paper site by actual cut,
spin/color and creation/removal unchanged. No AP second
transport, phase or later slot weight. -/
def actualFirstMixedKToAuthor432:
    OldInheritedExt432 N.val→ₐ[ℂ] ExteriorAlgebra ℂ (SignedSlot (Paper.ActualAuthorGeneratedExteriorRead432.Slot N)→₀ℂ):=
  ExteriorAlgebra.map (Finsupp.lmapDomain ℂ ℂ (actualOrdinaryNativeSignedToAuthor432 cutN))

variable (t rsel:ℝ)(halo:ℕ)
local notation "U" => A.rawNative z
local notation "D" => actualOldStartupFlagGeometry432 t U halo
variable (Q:ActualFirstRawTopCompulsoryReceipt432 N A.cut cutN U t rsel halo)
variable {K:Type}(KS:ActualOldMergedSelectedKRoster432 D K)
variable (row:ActualOrdinaryRowConstants)(bf:ℝ)(ζ:ℂ)
variable (selectedDifferenceExponent:K→List ℂ)(originalDivisor:K→ℂ)
variable (regions:K→List (ActualOldSelectedDuhamelRegion432
  (XuGap.ActualFiniteSU2OverlapU01.Slot N.val) (ActualOutputDecoratedRead N M)))
variable (completeReads:K→List (ActualOutputDecoratedRead N M))

/-- Genuine mixed raw scalar receipts and retained-N same
whole comparison region bank merged before native Wick.
No independent products of initial-owner operators. -/
def actualFirstMixedKBaseRoles432(i:K):
    ActualOldStartupMergedBaseRoles432 (N:=N)(Read:=ActualOutputDecoratedRead N M) where
  compulsoryExponent:=actualFirstRawTopCompulsoryExponent432 N A.cut cutN U t rsel halo Q KS row bf ζ i
  selectedDifferenceExponent:=selectedDifferenceExponent i
  originalDivisor:=originalDivisor i
  regions:=regions i
  completeReads:=completeReads i

/-- Flat target cutoff c, not the old convolution collar;
one whole raw factor per actual touched face in the final
merged true selected K. Literal target c=1 on the good
untouched plaquettes, no logarithm here. -/
def actualFirstMixedKCutoff432(c:Paper.SU2→ℝ)(i:K):ℂ:=
  ∏p∈actualOldMergedKCollarRoster432 D (KS.members i),
    (c (Paper.plaquette (actualNativeFieldToPaper (N*2) A.cut U)
      (siteEquiv (N*2) A.cut p.1) p.2.1 p.2.2):ℂ)

/-- Actual full mixed-grid merged residue entering original
Old K occurrence. For zero whole cutoff no reference
coefficient evaluation, no division. Same-level assigned
Wick has h=1, later actual marked consumer weights h once. -/
def actualFirstMixedKResidue432(c:Paper.SU2→ℝ)(i:K):
    ExteriorAlgebra ℂ (SignedSlot (Paper.ActualAuthorGeneratedExteriorRead432.Slot N)→₀ℂ):=
  let s:=actualFirstMixedKCutoff432 A z t halo KS c i
  if s=0 then 0 else s • actualFirstMixedKToAuthor432 (N:=N) cutN
    (actualOldStartupMergedKBase432
      (actualFirstMixedKResolvedReference432 A cutN HF ξF cubesF GF gf aF RF netF guardsVs z rate keep)
      (liftSpin spinJ)
      (actualFirstMixedKBaseRoles432 A cutN z t rsel halo Q KS row bf ζ
        selectedDifferenceExponent originalDivisor regions completeReads i))


/-- Direct actual selected source, no independently supplied
difference scalar or raw row fit. Every original selected
mask-difference key is evaluated on actual raw U by literal
F/C numeric worker. Original selected Duhamel region/guard
records and first divisor are supplied by the actual packing. -/
def actualFirstMixedKActualResidue432
    (hard:ActualHardRowConstants)(soft:ActualFirstSoftConstants)
    (topMID:ActualFlagshipWilsonTopFamily432)
    (oldGood commonGood:ActualFirstStartupDifferenceKey432 N→Bool)
    (selectedDifference:K→List (ActualFirstStartupDifferenceKey432 N))
    (c:Paper.SU2→ℝ)(i:K):
    ExteriorAlgebra ℂ (SignedSlot (Paper.ActualAuthorGeneratedExteriorRead432.Slot N)→₀ℂ):=
  let rawRow:=actualFirstRawTopRow432 hard soft.γ3
  let diff:=actualFirstStartupDifferenceList432 N A.cut cutN rawRow topMID
    U ζ oldGood commonGood selectedDifference
  actualFirstMixedKResidue432 A cutN HF ξF cubesF GF gf aF RF netF guardsVs z rate keep
    t rsel halo Q KS rawRow bf ζ diff originalDivisor regions completeReads c i

end Step17Source.Occupied.Marked
