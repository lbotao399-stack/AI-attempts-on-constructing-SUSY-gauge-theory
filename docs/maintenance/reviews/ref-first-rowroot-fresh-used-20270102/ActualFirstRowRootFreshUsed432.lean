import ActualFirstRowRootFiniteKeep432
import Step05ActualFirstAugmentedGasLocalUsedFiber432
import Step05ActualFirstAugmentedGasUsedGaussian432

/-! Fresh actual selected row-root scalar complete support and
original augmented OwnWindow/Used Gaussian reentry. Actual live
guard records remain supplied by their original source; no
retroactive old component indices. Source candidate. -/
noncomputable section
namespace Step17Source.Occupied.Marked.OlderReferenceFirst
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualRepairReferenceCell851
open Paper.ActualAuthorGeneratedExteriorRead432 OriginalActualCompletePathMatrix948
open scoped BigOperators Matrix
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable {I:Type}[Fintype I][DecidableEq I]
local notation "K"=>ActualOldOutputSclKey432 M
local notation "SupRec"=>ActualFirstCompleteSupportRecord432 N M (I:=I)

variable (step:ActualOrdinaryHistoryStep)(mesh:ActualFirstChildMeshFamily432 step)
variable (row:ActualOrdinaryRowConstants)(cutC:Paper.Lattice M)
variable (U:Config M.val)(v:ActualPhysicalRowScalars)
variable (X3:(ActualClassicalC3CoverKey432 M×ActualStationaryHChannel)→Finset (Paper.Lattice M))
variable (X4:(ActualClassicalC4CoverKey432 M×ActualStationaryHChannel)→Finset (Paper.Lattice M))

/-- Numerical raw external coarse reads are explicit guardCoarse
(and hence not repaired). Numerical repaired Jcl paths are
the actual coarse tokens, expanded through actual CC owner
closures by the original complete three-grid decoder.
No moving raw/mid or explicit Z introduced by the scalar VALUE.
The original genuine moving remote/sector/score queries remain
in the supplied original guard record. -/
def actualFirstRowRootSupportRecord432 (originalGuard:SupRec)(k:K):SupRec where
  reads:=originalGuard.reads++
    (actualFirstRowRootJclPhysicalReads432 cutC k).toList.map
      (ActualFirstPhysicalRead432.coarse N M)
  guardRaw:=originalGuard.guardRaw
  guardCoarse:=originalGuard.guardCoarse∪
    actualFirstOutputSclPhysicalRead432 step mesh row cutC v X3 X4 k
  structural:=originalGuard.structural∪firstFiniteScalarRawFailedSites U v cutC k
  explicitZ:=originalGuard.explicitZ

variable (L:ℕ)(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
variable (E:ActualFirstCompatibleReadExpansion432 N M)
variable {FineCell CoarseCell:Type}
variable (F:ActualAuxiliaryForestPaths N.val)
variable (CF:CellComplex (n:=(N*2).val)(Cell:=FineCell))
variable (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
variable (w:Windows I (Link (N*2).val×Fin 3))

/-- Adding pure coarse repaired tokens changes no moving
raw/MID/column/compatible/incoming role. Exact original raw
closure still contains all original guardRaw and every
genuine original guard role. -/
theorem firstRowRootMovingRawUnchanged (originalGuard:SupRec)(k:K):
    (actualFirstRowRootSupportRecord432 step mesh row cutC U v X3 X4 originalGuard k).raw E cutF cutN F CF=
      originalGuard.raw E cutF cutN F CF:=by
  classical
  simp [actualFirstRowRootSupportRecord432,ActualFirstCompleteSupportRecord432.raw,
    actualFirstCompleteRawRead432,actualFirstExpandedRaw432,actualFirstCompleteMIDRaw432,
    actualFirstExpandedMIDRaw432,actualFirstExpandedColumn432,actualFirstExpandedIncoming432,
    ActualFirstPhysicalRead432.rawSet,ActualFirstPhysicalRead432.midRawSet,
    ActualFirstPhysicalRead432.columnSet,ActualFirstPhysicalRead432.incomingSet,
    ActualFirstPhysicalRead432.compatibleSet,ActualFirstPhysicalRead432.rawRead,
    ActualFirstPhysicalRead432.midRawRead,ActualFirstPhysicalRead432.columnRead,
    ActualFirstPhysicalRead432.incomingRead,ActualFirstPhysicalRead432.compatibleRead,
    List.filterMap_append,List.filterMap_map]

theorem firstRowRootFailedSupport (originalGuard:SupRec)(k:K):
    firstFiniteScalarRawFailedSites U v cutC k⊆
      (actualFirstRowRootSupportRecord432 step mesh row cutC U v X3 X4 originalGuard k).support
        E L cutF cutN F CF CC w:=by
  intro x hx
  unfold ActualFirstCompleteSupportRecord432.support actualFirstRowRootSupportRecord432
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_right _ hx))))))

section RowDecode
variable {Z CoarseCell':Type}
variable (gc:Site M.val→SU2)(CC':CellComplex (n:=M.val)(Cell:=CoarseCell'))
  (aC:ℝ)(fitC:CoarseCell'→Site M.val→SU2)
variable (keep:Finset K)(weight:K→ℝ)(hw:∀k,0≤weight k)(uf:ℂ)
variable (Graph R Log:ActualHeldPathFamily Z (Slot M) (Slot M))
local notation "Arow"=>actualFirstRowRootScalarPath432 step mesh row cutC U gc CC' aC fitC
  v X3 X4 keep weight hw uf
local notation "Reg"=>((⟨Arow,fun _=>Arow.coef⟩):ActualHeldPathFamily Z (Slot M) (Slot M))
local notation "Scalar"=>actualHeldPathAdd432 (actualHeldPathAdd432 R Log) Reg
variable {Old Seed K0 Optional:Type*}[Fintype Old][DecidableEq Old]
  [DecidableEq Seed][DecidableEq K0][DecidableEq Optional]
local instance : Fintype (ActualPostGraphKey Graph.shape):=by
  letI:∀i j:Slot M,Fintype (Graph.shape.Path i j):=Graph.shape.finite
  infer_instance
local instance : Fintype (ActualClosedScalarKey Scalar.shape):=by
  letI:∀i:Slot M,Fintype (Scalar.shape.Path i i):=Scalar.shape.finite i i
  infer_instance
local instance : DecidableEq (ActualPostGraphKey Graph.shape):=Classical.decEq _
local instance : DecidableEq (ActualClosedScalarKey Scalar.shape):=Classical.decEq _
variable (mult:ActualStageExponentKey Graph.shape Scalar.shape Old→ℕ)
variable (Bset:Finset Seed)(Kset:Finset K0)(O:Finset Optional)
local notation "Bank"=>actualOccupiedSelectedBank mult Bset Kset O

/-- Decode from the literal new finite dependent path: R and
Log remain their previous actual roles, only the actual Reg
sum arm exposes the SAME original row-root key. -/
def firstActualRowRootSelectedKey432(k:ActualSelectedGasKey Bank):Option K :=
  match actualOldSelectedPostRoleOfKey432 Graph Scalar mult Bset Kset O k with
  | some (.inr q)=>match q.2 with
    | .inr p=>some p.val.val
    | .inl _=>none
  | _=>none

end RowDecode

/-- Fresh complete graph wrapper uses original augmented
OwnWindow construction for all selected new base keys and
existing actual Wick assignment routes, not a separate
T-only overlap graph. -/
section FreshAugmented
variable {Seed K0 Optional:Type*}[DecidableEq Seed][DecidableEq K0][DecidableEq Optional]
variable (Bank:ActualFiniteGasSelection (Seed:=Seed)(K:=K0)(Optional:=Optional))(nr:ℕ)
local notation "Aug"=>actualWickAugmentedBank Bank nr
local notation "AKey"=>ActualSelectedGasKey Aug
variable (baseRead:ActualSelectedGasKey Bank→ActualOutputDecoratedRead N M)
variable (routeRead:Fin nr→ActualOutputDecoratedRead N M)
variable (baseSupport:ActualSelectedGasKey Bank→SupRec)
variable (routeSupport:Fin nr→SupRec)

/-- The actual scalar shape decoder resolves the original new
closed row-root path key (all others use original read record).
Its path label is not chosen by current numerical value. -/
variable (rowKey:ActualSelectedGasKey Bank→Option K)

def firstActualRowRootAugmentedSupport432 (k:AKey):SupRec :=
  match actualWickAugmentedDecode Bank nr k with
  | .inr q=>routeSupport q
  | .inl q=>match rowKey q with
    | none=>baseSupport q
    | some s=>actualFirstRowRootSupportRecord432 step mesh row cutC U v X3 X4
      (baseSupport q) s

local notation "T"=>firstActualRowRootAugmentedSupport432 step mesh row cutC U v X3 X4
  Bank nr baseSupport routeSupport rowKey
local notation "D"=>actualFirstAugmentedGasWithWindows432 N M L cutF cutN w F CF CC
  Bank nr baseRead routeRead T
local notation "Comp"=>ActualPhysicalComponent N M L cutN Aug D

def firstActualRowRootLocalUsed432(c:Comp):Finset I:=
  actualFirstAugmentedGasLocalUsed432 N M L cutF cutN w F CF CC
    Bank nr baseRead routeRead T c

variable {RR:Type}[Fintype RR]
variable (A:Rows (Link (N*2).val×Fin 3) RR)

/-- Literal original full selected same-law principal Gaussian
factorization theorem on the freshly populated shape and own
window physical closure. No previous Used index reused. -/
def firstActualRowRootUsedGaussian432 (y:ℝ)(hy:0<y)(β:ℂ)(hβ:0<β.re)
    (hCov:(w.cov A).PosDef) :=
  actualFirstAugmentedGasUsedGaussian432 N M L cutF cutN w A F CF CC
    Bank nr baseRead routeRead T y hy β hβ hCov

end FreshAugmented
end Step17Source.Occupied.Marked.OlderReferenceFirst
