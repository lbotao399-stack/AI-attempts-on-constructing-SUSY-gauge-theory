import Step05ActualFirstGeneratedReferenceRead432
import Step05ActualFirstXHardReadDecoded432

/-! Original raw X and coarse/fine generated reference callback
split. All already-known numerical dependencies and ξ padding
attached to actual source labels. The original guard/priority
records must be supplied by the true selected occurrence roster,
and are never dropped even if clip/pass makes a raw value equal. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualRepairReferenceCell851 XuGap.ActualRepairedRouteReadSupport851
  XuGap.ActualReplicaPlaquette851
variable {N M:ℕ+}{FineCell CoarseCell:Type}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

def actualFirstXCoarseDependency432 (L:ℕ)(cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
    (e:Paper.Lattice N×Fin 4):Option (Paper.Lattice M×Fin 4):=
  (actualFirstXCoarseRead432 (m:=M.val) L ((siteEquiv N cutF).symm e.1,e.2)).map
    (fun l=>(siteEquiv M cutC l.1,l.2))

/-- On the actual coarse external argument, owner closure and frames,
original instruction centers and exact ξ-dependence padding, then
original actual declared sector/negative/priority records. -/
def actualFirstCoarseReadMap432
    (C:CellComplex (n:=M.val)(Cell:=CoarseCell))(cutC:Paper.Lattice M)
    (instructionSites:(Paper.Lattice M×Fin 4)→Finset (NativeSite M.val))
    (r:ℕ)
    (guards:(Paper.Lattice M×Fin 4)→List (ActualOutputDecoratedRead N M))
    (e:Paper.Lattice M×Fin 4):List (ActualOutputDecoratedRead N M):=
  actualCoarseReferenceReadSubset432 C cutC instructionSites r e::guards e

/-- Literal X raw physical subset from true registered tree/Q1
source, crossing-only coarse dependency, and original actual X guards.
The rawSubset must be the already-defined actualFirstXRegisteredCommonReadSubset432
from genuine chosen parent receipt (not arbitrary fixture). -/
def actualFirstXReadMap432
    (L:ℕ)(cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
    (rawSubset:(Paper.Lattice N×Fin 4)→ActualOutputDecoratedRead N M)
    (readC:(Paper.Lattice M×Fin 4)→List (ActualOutputDecoratedRead N M))
    (guards:(Paper.Lattice N×Fin 4)→List (ActualOutputDecoratedRead N M))
    (e:Paper.Lattice N×Fin 4):List (ActualOutputDecoratedRead N M):=
  rawSubset e::(match actualFirstXCoarseDependency432 L cutF cutC e with
    | none=>guards e
    | some q=>readC q++guards e)

/-- True incoming Vstar is Q_h of the actual raw HARD-FINE
generated reference, not the raw X clipping. The complete owner
closure and frame endpoints of BOTH hard halves are retained. -/
def actualFirstVstarFineClosure432
    (C:CellComplex (n:=(N*2).val)(Cell:=FineCell))(cutHard:Paper.Lattice (N*2))
    (e:CoarseLink N):Finset (Link (N*2).val):=
  let toNativeLink:=fun l:FineLink N=>((siteEquiv (N*2) cutHard).symm l.1,l.2)
  C.closure (C.owns (toNativeLink (firstLink N e))) ∪
    C.closure (C.owns (toNativeLink (secondLink N e)))

/-- Concrete numerical incoming reference callback subset in actual
fine coordinates; original fine instruction centers and true
dependence padding retain all queried physical sites. -/
def actualFirstVstarReadSubset432
    (C:CellComplex (n:=(N*2).val)(Cell:=FineCell))(cutHard:Paper.Lattice (N*2))
    (instructionSites:CoarseLink N→Finset (NativeSite (N*2).val))
    (r:ℕ)(e:CoarseLink N):ActualOutputDecoratedRead N M where
  fine:= { base:=(frameReads (actualFirstVstarFineClosure432 C cutHard e)).image
              (siteEquiv (N*2) cutHard)
           finePaths:=[]; midReads:=[e]; slots:=[]; comparisonDeletedSlots:=[]
           positiveTests:=∅; negativeTests:=∅; priorityReads:=∅; repairReads:=∅
           tagLawReads:=(actualInstructionCenterPadding432 (instructionSites e)
               (3*384*r)).image (fun s=>siteEquiv (N*2) cutHard (fromNativeSite s))
           windowReads:=∅; frozenReads:=∅ }
  output:=∅

def actualFirstVstarReadMap432
    (C:CellComplex (n:=(N*2).val)(Cell:=FineCell))(cutHard:Paper.Lattice (N*2))
    (instructionSites:CoarseLink N→Finset (NativeSite (N*2).val))
    (r:ℕ)(guards:CoarseLink N→List (ActualOutputDecoratedRead N M))
    (e:CoarseLink N):List (ActualOutputDecoratedRead N M):=
  actualFirstVstarReadSubset432 C cutHard instructionSites r e::guards e

end Step17Source.Occupied.Marked
