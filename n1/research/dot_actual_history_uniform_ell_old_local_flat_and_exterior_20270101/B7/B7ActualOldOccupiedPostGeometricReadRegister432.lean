import B7ActualOldOccupiedOneUsedScalarProtectedFamily432
import B7ActualOldGeometricCopyFullProtectedRead432

/-! Actual occupied graph/closed scalar geometric post read.
The original raw same-X/repair/loop paths are retained.
Add literal axial argument and inverse endpoint-frame reads,
complete regular U/hard arguments and actual 600r nested
seed/freezing decisions BEFORE physical component selection.
Actual original geometric support/argument roster and branch
tests remain typed source receipts. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 ActualFiniteSU2OverlapU01
  ActualNativeSignedPathStokes948 ActualNativeSignedRootedPredictor851
  ActualRepairReferenceCell851 ActualRepairCompatiblePair851
  ActualGeneratedSeedGeometry851 ActualGeneratedAffineMask851
  ActualOrdinaryProjectedComponentWindow851 ActualReplicaParent851 ActualReplicaPlaquette851
noncomputable section
variable {N M:ℕ+}{Seed Key I RR:Type}[Fintype Seed][DecidableEq Key]
  [Fintype I][DecidableEq I][Fintype RR]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Read"=>ActualOldPhysicalRead432 N.val M.val

/-- One actually registered geometric post root label. The
true numerical hull is distinct from its complete path list
and original exterior read/exclusion metadata. Graph root
has two output endpoints, scalar has its actual rooted trace
and no exterior endpoint rotation. -/
structure ActualOldOccupiedPostPathRegister432(N M:ℕ+) where
  len cut:ℕ
  hull:ActualOldOccupiedShortAxialHull432 N M
  args:List (ActualOldOccupiedOuterArgument432 N M)
  exteriorSites:Finset (Site M.val)
  rectangle:Finset (NativeSite M.val)
  tokens:List (ActualOldPhysicalRead432 N.val M.val)
  baseRaw:Finset (Link N.val)
  baseHeld:Finset (Link M.val)
  remainingGood:Finset (Site N.val)

variable (L:ℕ)(Q:ActualOldOccupiedPostPathRegister432 N M)

def actualOldOccupiedPostFineArgs432:Finset (Link N.val):=
  (Q.args.filterMap fun e=>match e with | .fine l=>some l | _=>none).toFinset

def actualOldOccupiedPostCoarseArgs432:Finset (Link M.val):=
  (Q.args.filterMap fun e=>match e with | .coarse l=>some l | _=>none).toFinset

/-- Actual coarse axial frame endpoints of each coarse b
and each rotated fine a argument (plus every output graph
exterior frame); no reference-frame repair token here. -/
def actualOldOccupiedPostAxialSites432:Finset (Site M.val):=
  actualOldPhysicalLinkEndpoints432 (actualOldOccupiedPostCoarseArgs432 Q) ∪
    (actualOldOccupiedPostFineArgs432 Q).image (fun e=>physicalParent L e.1) ∪ Q.exteriorSites

def actualOldOccupiedPostAxialPathReads432:Finset (Link M.val):=
  (actualOldOccupiedPostAxialSites432 L Q).biUnion fun x=>
    (actualRouteReads Q.hull.anchor (Q.hull.route x)).toFinset

def actualOldOccupiedPostCrossingCopyReads432:Finset (Link M.val):=
  ((actualOldOccupiedPostFineArgs432 Q).filter fun e=>crosses L e.1 e.2).image
    (fun e=>(physicalParent L e.1,e.2))

/-- Axial profile/raw input dependencies for the original
structural short candidate; failed uses all original decision
and raw support, never increments a numeric source count. -/
def actualOldOccupiedPostAdditionalRaw432:Finset (Link N.val):=
  if Q.len≤Q.cut then actualOldOccupiedPostFineArgs432 Q else ∅

def actualOldOccupiedPostAdditionalHeld432:Finset (Link M.val):=
  if Q.len≤Q.cut then actualOldOccupiedPostCoarseArgs432 Q ∪
    actualOldOccupiedPostAxialPathReads432 L Q ∪ actualOldOccupiedPostCrossingCopyReads432 L Q
  else ∅

variable (RF:ActualOldRHSRepairInstruction432 (n:=N.val))
variable (RC:ActualOldRHSRepairInstruction432 (n:=M.val))
variable (forest:ActualAuxiliaryForestPaths N.val)
variable (xiF:Link N.val→Finset (NativeSite N.val))
variable (xiC:Link M.val→Finset (NativeSite M.val))
variable (reg:Key→ActualOldOccupiedPostPathRegister432 N M)
variable (base:Key→ActualOrdinaryDecoratedRead N.val M.val)
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
local notation "raw" k=> (reg k).baseRaw∪actualOldOccupiedIncomingGoodReads432 (reg k).remainingGood∪
  actualOldOccupiedPostAdditionalRaw432 (reg k)
local notation "held" k=> (reg k).baseHeld∪actualOldOccupiedPostAdditionalHeld432 L (reg k)

def actualOldOccupiedPostRawComplete432(k:Key):Finset (Link N.val):=
  actualOldRHSCompleteFineRawRead432 RF forest (reg k).tokens (raw k)

/-- Raw protection uses the true ORIGINAL raw argument list,
not newly added axial-only candidate reads. The full enlarged
pregraph dependency list above still includes both. -/
def actualOldOccupiedPostOriginalRawArgs432(k:Key):Finset (Link N.val):=
  actualOldRHSCompleteFineRawRead432 RF forest (reg k).tokens
    ((reg k).baseRaw∪actualOldOccupiedIncomingGoodReads432 (reg k).remainingGood)

def actualOldOccupiedPostRegularComplete432(k:Key):Finset (Link N.val):=
  (actualOldOccupiedPostOriginalRawArgs432 RF forest reg k).filter fun e=>
    actualActiveLink sites L r tree e=true

def actualOldOccupiedPostDecoratedBase432(k:Key):ActualOrdinaryDecoratedRead N.val M.val:=
  actualOldRHSDecorateOwnerRead432 RF RC forest L (reg k).tokens (raw k) (held k)
    xiF xiC (base k)

-- Each actual geometric post key reuses the literal same
-- remoteness checker, with one proof-only index (k,0).
local notation "oneMult" =>fun (_:Key)=>1
local notation "copy" k=> (⟨k,⟨0,by decide⟩⟩:Σk:Key,Fin(oneMult k))

def actualOldOccupiedPostRemoteRegister432:
    ActualOldWholeSiteRemoteRead432 (N:=N)(M:=M) oneMult where
  stencil c:=ordinaryOutputCompleteSupport L
    (actualOldOccupiedPostDecoratedBase432 L RF RC forest xiF xiC reg base c.1)
  short c:=decide ((reg c.1).len≤(reg c.1).cut)
  rectangle c:=(reg c.1).rectangle
  nonTree c:=(actualOldOccupiedPostRawComplete432 RF forest reg c.1).filter fun e=>tree e=false

local notation "Rmt"=>actualOldOccupiedPostRemoteRegister432 L RF RC forest xiF xiC reg base tree

/-- Physical profile metadata used directly by current
occupied protected D/SL family. No independent remote Bool
or hard input radius source. -/
def actualOldOccupiedPostPhysicalGeometryFromRegister432(k:Key):
    ActualOldOccupiedPostPhysicalGeometry432 N M where
  cut:=(reg k).cut
  len:=(reg k).len
  remote:=actualOldWholeSiteCompleteRemote432 oneMult L sites r tree Rmt (copy k)
  hull:=(reg k).hull
  args:=(reg k).args
  hard:=actualOldOccupiedPostRegularComplete432 L RF forest reg sites r tree k
  remainingGood:=(reg k).remainingGood

/-- Final actual geometric current post read, including failed
negative tests in the genuine pregraph support. For long
labels no short 600r test is performed. Original selector
and clipping reads still come from (reg k).tokens/base. -/
def actualOldOccupiedPostDecorated432(k:Key):ActualOrdinaryDecoratedRead N.val M.val:=
  let D:=actualOldOccupiedPostDecoratedBase432 L RF RC forest xiF xiC reg base k
  {D with outputSupport:=D.outputSupport∪
    (if (reg k).len≤(reg k).cut then actualOldWholeSiteCompleteRemoteQuery432 oneMult L r Rmt (copy k)
     else ∅)}

theorem actualOldOccupiedPostFailedTrueSeed432(k:Key)(hlen:(reg k).len≤(reg k).cut)
    (hf:(actualOldOccupiedPostPhysicalGeometryFromRegister432 L RF RC forest xiF xiC reg base sites r tree k).remote=false):
    ∃s:Seed,∃y∈sites s,y∈
      (actualOldOccupiedPostDecorated432 L RF RC forest xiF xiC reg base r tree k).outputSupport:=by
  obtain ⟨s,y,hy,hq⟩:=actualOldWholeSiteCompleteRemoteFailed432 oneMult L sites r tree Rmt (copy k) hf
  refine ⟨s,y,hy,?_⟩
  exact Finset.mem_union_right _ (by simpa [hlen] using hq)

end
end Step17Source.Occupied.Marked
