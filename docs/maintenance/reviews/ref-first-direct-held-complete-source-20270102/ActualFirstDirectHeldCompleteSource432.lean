import ActualFirstDirectMeasuredGraphCaller432
import B7ActualFirstVariableCorrectedHeldCompletePrimitives432
import Step05ActualFirstCorrectedWickLiteralReadCallbacks432
import Step05ActualFirstCompleteProjectedOccurrenceGraph432

/-! Concrete first held Graph/Log/nine Wick primitive bank and
their original literal typed finite path reads, all through the SAME
actual corrected W/X/Vs/Us physical pair and actual primitive keep.
This is an unelaborated source candidate. Existing original non-value
guard/owner read callbacks are retained separately. -/
noncomputable section
namespace Step17Source.Occupied.Marked.OlderReferenceFirst
open Step17Source.Occupied.Marked Step17Source.Occupied.Marked.CorrectedFirst
open Step17Source.Occupied.Marked.CorrectedVariableFirst
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open Paper.ActualAuthorGeneratedExteriorRead432
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairReferenceCell851
open OriginalActualCompletePathMatrix948

/-- Exact finite constituent decoder: identical path definition
to actualPhysicalHeldFamily, and its retained original read list. -/
def finitePhysicalRead432 {Z I J A B Read:Type}
    (P:Z→ActualCountableColorPath I J Read)(z0:Z)
    (id:ActualHeldPhysicalPathIdentity P z0)
    (src:A→I×Fin 3)(dst:B→J×Fin 3)
    (keep:∀i j,Finset ((P z0).Path i j))
    (i:A)(j:B)(p:(actualPhysicalHeldFamily P z0 id src dst keep).shape.Path i j):List Read:=
  (P z0).reads (src i).1 (dst j).1 p.val

variable {N M:ℕ+}{FineCell CoarseCell I R:Type}
  [Fintype I][DecidableEq I][Fintype R]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable (A:ActualFirstHeldPhysicalCoordinates N I R)
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
variable (U:Config M.val)(gf:Site (N*2).val→SU2)(gc:Site M.val→SU2)
variable (CF:CellComplex (n:=(N*2).val)(Cell:=FineCell))
variable (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
variable (fitF:(A.used→ℝ)→FineCell→Site (N*2).val→SU2)
variable (fitC:CoarseCell→Site M.val→SU2)
variable (aF aC d0:ℝ)(χ:ℝ→ℝ)(forest:ActualAuxiliaryForestPaths N.val)
variable (η K a:ℝ)(wave:ℂ)
variable (tree:ActualStationaryPaperTree (N*2))(lower:ℤ)(lo hi:ℝ)
local notation "Z" => A.used→ℝ
local notation "Read" => ActualFirstPhysicalRead432 N M
local notation "rw" => actualFirstReadW432 N M cutF
local notation "rx" => actualFirstReadX432 N M cutF
local notation "rv" => actualFirstReadVs432 N M cutF
local notation "rc" => actualFirstReadUs432 N M cutC
local notation "F" => actualFirstVariableCorrectedLiteralReadWick432 A step.L (step.J-1) step.hL
  cutF cutC U gf gc CF CC fitF fitC aF aC d0 χ forest η K a wave
local notation "G" => actualFirstDirectCorrectedMeasuredGraphBank432 A step hNM cutF cutC
  U gf gc CF CC fitF fitC aF aC d0 χ forest η K a rw rx rc wave tree lower
local notation "C" => actualFirstCorrectedVariableHeldContour A step.L (step.J-1) step.hL
  cutF cutC U gf gc CF CC fitF fitC aF aC d0 χ forest η K a rw rx rc wave
local notation "z0" => (0:Z)

/-- Structural keep values only, fixed before any held coefficient
is read. Graph, Log and Wick must use the actual count/length
filtration of their genuine full banks. -/
structure ActualFirstDirectPhysicalKeep432 where
  wick:ActualWickPrimitiveKeep (F z0)
  graph:∀i j,Finset ((G z0).Path i j)
  log:Finset (ActualPhysicalContourRootKey (C z0))

variable (keep:ActualFirstDirectPhysicalKeep432 A step hNM cutF cutC U gf gc CF CC fitF fitC
  aF aC d0 χ forest η K a wave tree lower)

def actualFirstDirectWickFamilies432:ActualHeldWickPrimitiveFamilies Z N M:=
  actualFirstVariableCorrectedHeldCompletePrimitives A step.L (step.J-1) step.hL
    cutF cutC U gf gc CF CC fitF fitC aF aC d0 χ forest η K a rw rx rv rc wave keep.wick

def actualFirstDirectGraphFamily432':ActualHeldPathFamily Z (Slot M) (Slot M):=
  actualFirstDirectCorrectedMeasuredGraphFamily432 A step hNM cutF cutC U gf gc CF CC fitF fitC
    aF aC d0 χ forest η K a rw rx rc wave tree lower keep.graph

def actualFirstDirectLogFamily432:ActualHeldPathFamily Z (Slot M) (Slot M):=
  actualFirstCorrectedVariableHeldCompressionLogFamily A step.L (step.J-1) step.hL
    cutF cutC U gf gc CF CC fitF fitC aF aC d0 χ forest η K a rw rx rc wave lo hi keep.log

/-- Graph reads at the exact actual resolved author slot and
actual centered coarse site; read callbacks already undo centering
and return original native coarse/MID tokens. -/
def actualFirstDirectGraphReads432(i j:Slot M)
    (p:(actualFirstDirectGraphFamily432' A step hNM cutF cutC U gf gc CF CC fitF fitC
      aF aC d0 χ forest η K a wave tree lower keep).shape.Path i j):List Read:=
  (G z0).reads (actualCoarseCenteredSlot cutC i).1 (actualCoarseCenteredSlot cutC j).1 p.val

/-- Root scalar key passes through two actual subtypes: selected
Finite root roster then exact author anchor filter. No additional
root color/spin count and no second contour draw. -/
def actualFirstDirectLogReads432(i j:Slot M)
    (p:(actualFirstDirectLogFamily432 A step hNM cutF cutC U gf gc CF CC fitF fitC
      aF aC d0 χ forest η K a wave tree lower lo hi keep).shape.Path i j):List Read:=
  let q:=p.val.val
  ((C z0).bank 0).reads q.1 q.1 q.2

/-- Numerical read union is only the literal constituent path.
Keep original guardRaw, guardCoarse, structural and explicitZ
fields in full, even if the physical coefficient vanishes. -/
def appendFirstPrimitiveRead432 (r:ActualFirstCompleteSupportRecord432 N M (I:=I))
    (read:List Read):ActualFirstCompleteSupportRecord432 N M (I:=I):=
  {r with reads:=r.reads++read}

/-- Same actual reindexing for the WICK finite primitive paths.
These seven native input-only banks share the actual fine slot
map; the two sharp open ends retain their different maps. The
caller resolves each numbered assignment via its constituent
original finite path rather than using a new physical read list. -/
def directFirstFineWickReads432
    (P:ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
    (i j:Slot N)(p:P.Path (actualFineCenteredSlot step.L cutF i).1
                          (actualFineCenteredSlot step.L cutF j).1):List Read:=
  P.reads _ _ p
def directFirstParticleWickReads432
    (P:ActualCountableColorPath (SpinSite M) (SpinSite N) Read)
    (i:Slot M)(j:Slot N)(p:P.Path (actualCoarseCenteredSlot cutC i).1
                                (actualFineCenteredSlot step.L cutF j).1):List Read:=
  P.reads _ _ p
def directFirstHoleWickReads432
    (P:ActualCountableColorPath (SpinSite N) (SpinSite M) Read)
    (i:Slot N)(j:Slot M)(p:P.Path (actualFineCenteredSlot step.L cutF i).1
                                (actualCoarseCenteredSlot cutC j).1):List Read:=
  P.reads _ _ p

end Step17Source.Occupied.Marked.OlderReferenceFirst
