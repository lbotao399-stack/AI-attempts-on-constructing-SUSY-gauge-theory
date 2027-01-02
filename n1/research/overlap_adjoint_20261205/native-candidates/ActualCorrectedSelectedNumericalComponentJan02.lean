import ActualOriginalCorrectedUsedNumericJan02
import ActualOriginalCorrectedReadRosterJan02
import B7ActualOldGammaFullOwnerRoster432
import B7ActualOldNativeCoarseSelectedPost432

/-! Corrected finite source selection on the exact existing
global numbered bank. Unlike the old fixed component, new
raw/repair/coarse read supports are included BEFORE whole-owner
overlap graph formation. Supply the actual corrected numerical
family from ActualOriginalCorrectedUsedNumericJan02, never
a separate independently integrated graph/scalar. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.OriginalCorrectedSelectedNumericsJan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked.OriginalCorrectedReadRosterJan02
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualRepairReferenceCell851
open XuGap.ActualOrdinaryProjectedComponentWindow851 XuGap.ActualGeneratedComponentIntegrated851
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open Paper.ActualAuthorGeneratedExteriorRead432
open scoped BigOperators

variable {N M:ℕ+}{Seed E K Optional Chart:Type}
  [Fintype Seed][DecidableEq Seed][Fintype E][DecidableEq E]
  [DecidableEq K][DecidableEq Optional]
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "NS" => XuGap.ActualFiniteSU2OverlapU01.Slot M.val
local notation "PS" => Paper.ActualAuthorGeneratedExteriorRead432.Slot M
variable [LinearOrder NS][DecidableEq NS][LinearOrder (EndLabel NS)]
variable (cutC:Paper.Lattice M)(D SL:ActualHeldPathFamily Chart PS PS)
local notation "Dn" => actualOldNativeCoarseHeldPath432 M cutC D
local notation "SLn" => actualOldNativeCoarseHeldPath432 M cutC SL
local instance : Fintype (ActualPostGraphKey Dn.shape):=by
  letI:∀i j:NS,Fintype (Dn.shape.Path i j):=Dn.shape.finite
  infer_instance
local instance : Fintype (ActualClosedScalarKey SLn.shape):=by
  letI:∀i:NS,Fintype (SLn.shape.Path i i):=fun i=>SLn.shape.finite i i
  infer_instance
local instance : DecidableEq (ActualPostGraphKey Dn.shape):=Classical.decEq _
local instance : DecidableEq (ActualClosedScalarKey SLn.shape):=Classical.decEq _
variable (mult:ActualStageExponentKey Dn.shape SLn.shape E→ℕ)
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)
local notation "Owner" => originalFullSeedComponent851 sites r
local instance : DecidableEq Owner:=Classical.decEq _
variable (Kset:Finset K)(O:Finset Optional)
local notation "Bset" => actualOldGlobalFullOwnerRoster432 sites r
local notation "Bank" => actualOccupiedSelectedBank mult Bset Kset O
local notation "Key" => ActualSelectedGasKey Bank
variable (L:ℕ)(cutF:Paper.Lattice N)
variable {FineCell CoarseCell:Type}
variable (assigned:Finset (Link N.val))(forest:ActualAuxiliaryForestPaths N.val)
variable (CF:CellComplex (n:=N.val)(Cell:=FineCell))
variable (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
variable (oldRead:Key→ActualOrdinaryDecoratedRead N.val M.val)
variable (completeReads:Key→List (CorrectedRead N.val M.val))
variable (guardRaw explicitFine:Key→Finset (Link N.val))
variable (guardCoarse:Key→Finset (Link M.val))

/-- This is the actual pre-owner decorated record. Added true
support is projected once on the genuine single-site family;
the old raw/explicit coordinates remain unchanged in the
existing record. Their COMPLETE raw/Used union is specified
by correctedComponentRaw below, not omitted. -/
def actualCorrectedPreOwnerRead (k:Key):ActualOrdinaryDecoratedRead N.val M.val :=
  let more:=correctedAddedSupport L assigned forest CF CC (completeReads k)
    (guardRaw k) (explicitFine k) (guardCoarse k)
  {oldRead k with outputSupport:=(oldRead k).outputSupport∪more}
local notation "read0" =>actualCorrectedPreOwnerRead N M cutC D SL mult sites r Kset O
  L assigned forest CF CC oldRead completeReads guardRaw explicitFine guardCoarse
local notation "read" =>actualOldGlobalOwnerDecoratedGraphRead432 sites r mult Kset O cutF read0

/-- The actual whole-owner component is formed only after the
corrected original read support has been inserted. -/
def actualCorrectedComponent (i:Key):ActualPhysicalComponent N M L cutF Bank read :=
  actualPhysicalComponentOf N M L cutF Bank read i

variable (i:Key)
local notation "c" =>actualPhysicalComponentOf N M L cutF Bank read i
variable (global:List Key)(hn:global.Nodup)(hg:∀j:Key,j∈global)

def actualCorrectedOrderedKeys:
    ActualOldOrderedComponentKeys432 Dn.shape SLn.shape mult Bset Kset O N M L cutF read c where
  keys:=global.filter (fun k=>decide (k∈c.val))
  nodup:=hn.filter _
  exact:=fun k=>by simp [hg k]

def actualCorrectedSelectedRoles:List (ActualOldComponentInheritedRole432 Dn.shape SLn.shape mult):=
  actualOldComponentInheritedRoles432 Dn.shape SLn.shape mult Bset Kset O N M L cutF read c
    {keys:=global.filter (fun k=>decide (k∈c.val)),nodup:=hn.filter _,
      exact:=fun k=>by simp [hg k]}

/-- Additional actual physical raw support from all newly
corrected compatible/column/repair queries of the selected
component. Union this with original raw registration, including
mandatory/optional/guard and ratio endpoint read packets,
before choosing Used. No new local affine A is assembled. -/
def correctedComponentRaw (oldRaw:Finset (Link N.val)):Finset (Link N.val):=
  oldRaw∪c.val.biUnion (fun k=>correctedFullRaw L assigned forest CF (completeReads k)
    (guardRaw k∪explicitFine k))

def correctedComponentCoarse (oldCoarse:Finset (Link M.val)):Finset (Link M.val):=
  oldCoarse∪c.val.biUnion (fun k=>correctedFullCoarse L assigned forest CC (completeReads k)
    (guardCoarse k))

def actualCorrectedSelectedOwners:Finset Owner :=
  actualOldGammaFullOwners432 sites r mult Kset O L cutF read0 c

/-- The selected current post-Wick value contains only the
actual numbered graph/scalar factors of this corrected
component, with original first-incidence factorial separate. -/
def actualCorrectedSelectedPost (z:Chart):GraphExt NS :=
  actualOldNativeCoarseSelectedPostValue432 M cutC D SL mult L cutF Bset Kset O read c z

def actualCorrectedSelectedDivisor (z:Chart):ℂ :=
  actualOldNativeCoarseSelectedFirstDivisor432 M cutC D SL mult L cutF Bset Kset O read c z

end Step17Source.Occupied.OriginalCorrectedSelectedNumericsJan02
end
#print axioms Step17Source.Occupied.OriginalCorrectedSelectedNumericsJan02.actualCorrectedSelectedRoles
#print axioms Step17Source.Occupied.OriginalCorrectedSelectedNumericsJan02.correctedComponentRaw
#print axioms Step17Source.Occupied.OriginalCorrectedSelectedNumericsJan02.actualCorrectedSelectedOwners
#print axioms Step17Source.Occupied.OriginalCorrectedSelectedNumericsJan02.actualCorrectedSelectedPost
