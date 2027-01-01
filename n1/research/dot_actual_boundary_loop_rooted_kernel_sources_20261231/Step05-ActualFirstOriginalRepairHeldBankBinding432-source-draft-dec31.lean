import Step05ActualFirstHeldVariableSameX432
import Step05ActualFirstLiteralRepairGuardRoster432
import Step05ActualOriginalOrderedOrientedNet432

/-! Actual first variable-m same-X Wick family: instantiate Read
with complete original decorated occurrences, actual raw hard-fine
and coarse ordered repair frame schedules, registered raw crossing
read subset, BOTH Vstar hard-half instruction windows. No arbitrary
fitF/fitC or readX/readVs callbacks. Other actual original sector
guards remain their own input; no analytic hIso price claim. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open Paper.ActualAuthorGeneratedExteriorRead432
open OriginalActualCompletePathMatrix948
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualRepairRectCuts432
  XuGap.ActualRepairInstructionOrbit851 XuGap.ActualRepairReferenceCell851
  XuGap.ActualRepairReferenceSchedule851
variable {N M:ℕ+}{I R:Type}[Fintype I][DecidableEq I][Nonempty I][Fintype R]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
local instance (k:ℕ):DecidableEq (RecordDisplacement k):=Classical.decEq _
local instance : NeZero (384*(N*2).val):=⟨by have hh:0<(N*2).val:=by positivity;omega⟩
local instance : NeZero (384*M.val):=⟨by have hh:0<M.val:=by positivity;omega⟩

variable (A:ActualFirstHeldPhysicalCoordinates N I R)
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
  (cutN:Paper.Lattice N)(cutOut:Paper.Lattice M)(Ucopy:Paper.GaugeField (N*2))
  (T:ActualFirstProtectedReferenceTable432 N M (I:=I) step hNM cutN (cutN+1) Ucopy)
  (tree:ActualStationaryPaperTree (N*2))(forest:ActualAuxiliaryForestPaths N.val)
variable (HF HC:ℕ)
variable (ξF:DisplacementFields (n:=(N*2).val) (384*(1000*HF))×ScaledMarks (N*2).val PhysicalSignedTagGroup)
variable (ξC:DisplacementFields (n:=M.val) (384*(1000*HC))×ScaledMarks M.val PhysicalSignedTagGroup)
variable (cubesF:Finset (PeriodicRect432 (N*2).val HF))
  (cubesC:Finset (PeriodicRect432 M.val HC))
variable (GF:ActualPeriodicStratificationReceipt432 (1000*HF) ξF cubesF)
  (GC:ActualPeriodicStratificationReceipt432 (1000*HC) ξC cubesC)
local notation "CF" => actualPeriodicCellComplex432 (1000*HF) ξF cubesF GF
local notation "CC" => actualPeriodicCellComplex432 (1000*HC) ξC cubesC GC
variable (U:Config M.val)(gf:Site (N*2).val→SU2)(gc:Site M.val→SU2)
variable (aF aC d0:ℝ)(RF RC:ℕ→ℝ)(netF netC:Finset SU2)(χ:ℝ→ℝ)

/-- Fine generated reference uses the actual held raw hard-fine
array A.rawNative z and original Haar frame gf, never raw MID
or independently refitted ξ. -/
def actualFirstLiteralFitF432 (z:A.used→ℝ):
    Frames (N*2).val (ActualPeriodicCell432 (1000*HF) ξF cubesF):=
  actualFirstGeneratedReferenceFit432 CF (A.rawNative z) gf aF RF
    (actualPeriodicDimensionRank432 (1000*HF) ξF cubesF)
    (actualOriginalPhysicalOrderedCellNet432 (1000*HF) ξF cubesF netF) 5

def actualFirstLiteralFitC432:
    Frames M.val (ActualPeriodicCell432 (1000*HC) ξC cubesC):=
  actualFirstGeneratedReferenceFit432 CC U gc aC RC
    (actualPeriodicDimensionRank432 (1000*HC) ξC cubesC)
    (actualOriginalPhysicalOrderedCellNet432 (1000*HC) ξC cubesC netC) 5

variable (guardsC:(Paper.Lattice M×Fin 4)→List (ActualOutputDecoratedRead N M))
variable (guardsVs guardsX:(Paper.Lattice N×Fin 4)→List (ActualOutputDecoratedRead N M))
variable (m:ℕ)(hL:0<step.L)(η K a:ℝ)(wave:ℂ)

/-- The Read carrier is literal physical occurrence support. The
coarse crossing depends on actual first crossing map in registered
raw subset; the original two fine halves remain distinct read labels.
Cubes/ξ are the actual original generated lists at call site, and
original sector guards retain all remaining test/score roles. -/
def actualFirstLiteralRepairHeldWick432 (z:A.used→ℝ):
    ActualPhysicalWickPrimitiveBank N M (ActualOutputDecoratedRead N M):=
  A.firstVariableWickSameXDistinctP1432 step.L m hL cutN cutOut U gf gc CF CC
    (actualFirstLiteralFitF432 A HF ξF cubesF GF gf aF RF netF)
    (actualFirstLiteralFitC432 HC ξC cubesC GC U gc aC RC netC)
    aF aC d0 χ forest η K a
    (actualFirstLiteralVstarReadMap432 HF CF A.cut guardsVs)
    (actualFirstLiteralXReadMap432 HC step.L CC cutN cutOut
      (actualFirstXRegisteredCommonReadSubset432 step hNM cutN cutOut Ucopy T tree forest)
      guardsC guardsX)
    (actualFirstLiteralCoarseReadMap432 HC CC cutOut guardsC) wave z

/-- Exact first variable held family kept-label read from the
actual emitted Ep path, not reconstructed from numerical values.
The source lower raw read prefix is separately preserved by the
registered parent receipt theorem. -/
def actualFirstLiteralEpRead432
    (i:Slot M)(j:Slot N)
    (p:(actualFirstLiteralRepairHeldWick432 A step hNM cutN cutOut Ucopy T tree forest
      HF HC ξF ξC cubesF cubesC GF GC U gf gc aF aC d0 RF RC netF netC χ
      guardsC guardsVs guardsX m hL η K a wave 0).Ep.Path
      (actualCoarseCenteredSlot cutOut i).1 (actualFineCenteredSlot step.L cutN j).1):
    List (ActualOutputDecoratedRead N M):=
  (actualFirstLiteralRepairHeldWick432 A step hNM cutN cutOut Ucopy T tree forest
      HF HC ξF ξC cubesF cubesC GF GC U gf gc aF aC d0 RF RC netF netC χ
      guardsC guardsVs guardsX m hL η K a wave 0).Ep.reads
      (actualCoarseCenteredSlot cutOut i).1 (actualFineCenteredSlot step.L cutN j).1 p

end Step17Source.Occupied.Marked
