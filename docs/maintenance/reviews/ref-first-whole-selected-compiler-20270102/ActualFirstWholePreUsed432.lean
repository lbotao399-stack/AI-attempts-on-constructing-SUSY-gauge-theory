import ActualFirstNumberedOldAndAssignment432
import ActualFirstRowRootFreshUsed432
import ActualFirstRawPhysicalOuterRead432
import ActualFirstAugmentedDivisor432
import ActualFirstXiScheduledReference432

/-! Original bare first numbered branch structural graph. No
numerical coefficient decides a source group. The existing
corrected raw/MID/output/repair/own-window read decoder is used
before local Used. Source candidate, not a strict replay. -/
noncomputable section
namespace Step17Source.Occupied.Marked.OlderReferenceFirst
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualRepairReferenceCell851
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable {I:Type}[Fintype I][DecidableEq I]
local notation "SupRec"=>ActualFirstCompleteSupportRecord432 N M (I:=I)
variable {V f:Type*}[Fintype V][DecidableEq V]

/-- Erase numerical values only, not structurally possible basis
support, multiplicity, scalar-only contacts or zero branch labels. -/
def firstNumberedBlockShape432 {σ:Type*}(b:ActualNumberedBlockWord432 V σ):
    List σ×Finset V := (b.word,b.origins)

def firstNumberedBranchShape432(b:ActualFirstNumberedBranch432 V f):=
  (b.raw.map firstNumberedBlockShape432,
   b.old.map firstNumberedBlockShape432,b.comp.map firstNumberedBlockShape432)

def firstNumberedOriginGroups432(b:ActualFirstNumberedBranch432 V f):List (Finset V):=
  b.raw.map ActualNumberedBlockWord432.origins++
  b.old.map ActualNumberedBlockWord432.origins++
  b.comp.map ActualNumberedBlockWord432.origins

/-- Every actual shared scalar/CAR/contact source joins its original
source users even if no Wick slot survives. The old root and every
actual block origin are retained; no auxiliary numerical exponent. -/
def firstWholeJoinedSourceSupport432
    (base:V→SupRec)(anchor:V→NativeSite M.val)(groups:List (Finset V))(v:V):SupRec:=by
  classical
  let g:=((groups.filter fun s=>v∈s).foldl (·∪·) {v})
  let s:SupRec:=(g.toList.map base).foldl mergeFirstActualSupport432 (base v)
  exact {s with structural:=s.structural∪g.image anchor}

/-- Whole source origin groups are chosen from actual branch
shape, not from any z-dependent numerical values. The complete
moving route record already contains literal numeric path reads,
partner origins and the same row-root scalar/failed owner record. -/
def firstWholeSourceRouteSupport432
    (base:V→SupRec)(anchor:V→NativeSite M.val)(groups:List (Finset V))
    (route:SupRec)(origins:Finset V):SupRec:=by
  classical
  let s:SupRec:=(origins.toList.map (firstWholeJoinedSourceSupport432 base anchor groups)).foldl
    mergeFirstActualSupport432 route
  exact {s with structural:=s.structural∪origins.image anchor}

section LiteralRawOrigins
variable (L:ℕ)(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)

/-- Native root of the actual Paper.fieldStrength single raw
plaquette, and its exact four stored-link query order. The
last two positive stored matrices are used adjointed. -/
def firstLiteralRawMarkReads432(m:RawPhysicalMark N):List (ActualFirstPhysicalRead432 N M):=
  let x:=markedMIDSite432 m
  let mid:Site N.val:=(siteEquiv N cutN).symm x
  let raw:Site (N*2).val:=(siteEquiv (N*2) cutF).symm (Paper.fineSite x)
  [.midSite mid]++match m with
  | .bilinear ..=>[]
  | .strength _ ρ σ _ _=>[.raw (raw,ρ),.raw (advance raw ρ,σ),
      .raw (advance raw σ,ρ),.raw (raw,σ)]

def firstLiteralRawMarkAnchor432(m:RawPhysicalMark N):NativeSite M.val:=
  nativeCenteredParent (m:=M.val) L ((siteEquiv N cutN).symm (markedMIDSite432 m))

def firstLiteralRawMarkSupport432(m:RawPhysicalMark N)(originalGuard:SupRec):SupRec:=
  {originalGuard with reads:=originalGuard.reads++firstLiteralRawMarkReads432 cutF cutN m,
    structural:=insert (firstLiteralRawMarkAnchor432 L cutN m) originalGuard.structural}

variable {Seed K Optional:Type*}[DecidableEq Seed][DecidableEq K][DecidableEq Optional]
variable (Bank:ActualFiniteGasSelection (Seed:=Seed)(K:=K)(Optional:=Optional))
variable (marks:List (RawPhysicalMark N))
local notation "MarkBank"=>actualWickAugmentedBank Bank marks.length

/-- Real marker-origin geometry vertices, one per ORIGINAL
external raw occurrence, even when centered word has degree0.
No new exponent, no optional Mayer selection, no factorial. -/
def firstLiteralRawNumberedOrigins432:
    List (RawNumberedOccurrence432 (ActualSelectedGasKey MarkBank) N):=
  List.ofFn fun i:Fin marks.length=>(actualWickAugmentedRouteKey Bank marks.length i,marks.get i)

def firstLiteralMarkedBaseSupport432(base:ActualSelectedGasKey Bank→SupRec)
    (guard:Fin marks.length→SupRec)(v:ActualSelectedGasKey MarkBank):SupRec:=
  match actualWickAugmentedDecode Bank marks.length v with
  | .inl k=>base k
  | .inr i=>firstLiteralRawMarkSupport432 L cutF cutN (marks.get i) (guard i)

def firstLiteralMarkedBaseAnchor432(base:ActualSelectedGasKey Bank→NativeSite M.val)
    (v:ActualSelectedGasKey MarkBank):NativeSite M.val:=
  match actualWickAugmentedDecode Bank marks.length v with
  | .inl k=>base k
  | .inr i=>firstLiteralRawMarkAnchor432 L cutN (marks.get i)

/-- The subsequent assignment graph uses Bank=MarkBank, with
actual numbered Old/comparison origin keys injected by the
original actualWickAugmentedOldKey. Original copy divisor uses
the OLD key double injection, never marker/route counts. -/
def firstLiteralMarkedOldKey432(k:ActualSelectedGasKey Bank):ActualSelectedGasKey MarkBank:=
  actualWickAugmentedOldKey Bank marks.length k
end LiteralRawOrigins

section LiteralRepairReads
variable (L:ℕ)(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
variable {FineCell CoarseCell:Type}(F:ActualAuxiliaryForestPaths N.val)
variable (CF:CellComplex (n:=(N*2).val)(Cell:=FineCell))
variable (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
local notation "E"=>actualFirstCompatibleCommonFineExpansion432 N M F L

/-- Only actually repaired token families invoke a repair frame:
raw incoming Vstar hard children and coarse Us/column reads.
Original guardRaw/guardCoarse raw-link queries are NOT automatically
new repaired values. Other actual repair-guard keys are separate. -/
def firstWholeRepairedRawLinks432(s:SupRec)
    (other:Finset (Link (N*2).val)):Finset (Link (N*2).val):=
  (((actualFirstExpandedIncoming432 N M E s.reads).biUnion
    (actualFirstMIDHardReadSet432 N cutF cutN))∪other).biUnion
    (fun e=>CF.closure (CF.owns e))

def firstWholeRepairedCoarseLinks432(s:SupRec)
    (other:Finset (Link M.val)):Finset (Link M.val):=
  ((actualFirstExpandedCoarse432 N M E s.reads∪other).biUnion
    (fun e=>CC.closure (CC.owns e)))∪
  ((actualFirstExpandedColumn432 N M E s.reads).biUnion
    (actualOldColumnCoarseReads432 L CC))

/-- Explicit source repair closure and actual scheduled instruction
centers. Extra guard roles are original physical repaired link keys,
not a new independent draw or guessed numerical support. -/
def firstWholeReferenceKeys432(s:SupRec)
    (old:Finset (ActualReferenceKey N M))
    (rawOther:Finset (Link (N*2).val))(coarseOther:Finset(Link M.val))
    (rawFrames:Finset (Site (N*2).val))(coarseFrames:Finset (Site M.val)):=
  firstRawCompleteReferenceKeys432 N M old
    (firstWholeRepairedRawLinks432 L cutF cutN F CF s rawOther)
    (firstWholeRepairedCoarseLinks432 L F CC s coarseOther) rawFrames coarseFrames

def firstWholeFineXiCenters432(H:ℕ)(s:SupRec)
    (rawOther:Finset(Link (N*2).val))(extra:Finset Index):Finset Index:=
  extra∪actualFirstXiRecordCenters432 H
    (firstWholeRepairedRawLinks432 L cutF cutN F CF s rawOther)

def firstWholeCoarseXiCenters432(H:ℕ)(s:SupRec)
    (coarseOther:Finset(Link M.val))(extra:Finset Index):Finset Index:=
  extra∪actualFirstXiRecordCenters432 H
    (firstWholeRepairedCoarseLinks432 L F CC s coarseOther)

end LiteralRepairReads

section ActualGraph
variable (L:ℕ)(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
variable (w:Windows I (Link (N*2).val×Fin 3))
variable {FineCell CoarseCell:Type}(F:ActualAuxiliaryForestPaths N.val)
variable (CF:CellComplex (n:=(N*2).val)(Cell:=FineCell))
variable (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
variable {Seed K Optional:Type*}[DecidableEq Seed][DecidableEq K][DecidableEq Optional]
variable (Bank:ActualFiniteGasSelection (Seed:=Seed)(K:=K)(Optional:=Optional))(nr:ℕ)
local notation "V0"=>ActualSelectedGasKey Bank
local notation "Aug"=>actualWickAugmentedBank Bank nr
local notation "Key"=>ActualSelectedGasKey Aug
variable (b:ActualFirstNumberedBranch432 V0 f)
variable (base:V0→SupRec)(anchor:V0→NativeSite M.val)
variable (route:Fin nr→SupRec)(origin:Fin nr→Finset V0)
local notation "groups"=>firstNumberedOriginGroups432 b
local notation "T0"=>firstWholeJoinedSourceSupport432 base anchor groups
local notation "T1"=>fun i=>firstWholeSourceRouteSupport432 base anchor groups (route i) (origin i)

/-- `base` already includes original row-root new physical scalar
read, entire raw repaired/coarse owner closures including negative
queries, all original optional/mandatory role and explicit Z reads.
`route` is the actual decoded assignment path, NOT a new kernel. -/
def firstWholePreUsedSupport432(k:Key):SupRec:=
  match actualWickAugmentedDecode Bank nr k with
  | .inl v=>T0 v
  | .inr i=>T1 i

-- Pure original outer instruction/reference read projections. The
-- callbacks must come from complete true support T0/T1; they must
-- not choose or change a numerical fit. These are held-law inputs.
variable (baseRead:V0→ActualOutputDecoratedRead N M)
variable (routeRead:Fin nr→ActualOutputDecoratedRead N M)
variable (baseRef:V0→Finset (ActualFirstRawOccupiedReferenceKey432 N M))
variable (routeRef:Fin nr→Finset (ActualFirstRawOccupiedReferenceKey432 N M))
variable (baseFine baseCoarse:V0→Finset Index)
variable (routeFine routeCoarse:Fin nr→Finset Index)(rF rC:ℕ)
local notation "D0"=>actualFirstRawOuterDecoratedRead432 N M L cutF cutN
  baseRead baseRef baseFine baseCoarse rF rC
local notation "D1"=>actualFirstRawOuterDecoratedRead432 N M L cutF cutN
  routeRead routeRef routeFine routeCoarse rF rC
local notation "T"=>firstWholePreUsedSupport432 Bank nr b base anchor route origin

/-- Same original selected graph with all source, complete actual
outer raw/coarse references and own physical window reads. The
outer-only halo never fabricates an extra Gaussian draw. -/
def firstWholeActualGraph432(k:Key):ActualOutputDecoratedRead N M:=
  actualFirstAugmentedGasWithWindows432 N M L cutF cutN w F CF CC
    Bank nr D0 D1 T k
local notation "Graph"=>firstWholeActualGraph432 L cutF cutN w F CF CC Bank nr
  b base anchor route origin baseRead routeRead baseRef routeRef
  baseFine baseCoarse routeFine routeCoarse rF rC
local notation "Comp"=>ActualPhysicalComponent N M L cutN Aug Graph

def firstWholeActualUsed432(c:Comp):Finset I:=
  actualFirstAugmentedGasLocalUsed432 N M L cutF cutN w F CF CC Bank nr D0 D1 T c

variable {RR:Type}[Fintype RR](A:Rows (Link (N*2).val×Fin 3) RR)
/-- Original exact principal Covariance, not an independently
fitted component metric. No old graph indices are reused. -/
def firstWholeActualGaussianFactor432(y:ℝ)(hy:0<y)(β:ℂ)(hβ:0<β.re)
    (hCov:(w.cov A).PosDef):=
  actualFirstAugmentedGasUsedGaussian432 N M L cutF cutN w A F CF CC
    Bank nr D0 D1 T y hy β hβ hCov

end ActualGraph
end Step17Source.Occupied.Marked.OlderReferenceFirst
