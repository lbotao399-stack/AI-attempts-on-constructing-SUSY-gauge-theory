import ActualFirstScalarFailedRetainedOwner432
import ActualOldSelectedComponentPostReadRegistry432
import ActualFiniteColorPathReadRegistry432
import Step05ActualIsolatedRouteSupport432

/-! Actual finite regroup reentry to original selected post graph
and closed scalar read compiler. Recompute graph on the new
structural shape BEFORE numbering. Source candidate. -/
noncomputable section
namespace Step17Source.Occupied.Marked.OlderReferenceFirst
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Paper.ActualAuthorGeneratedExteriorRead432
open OriginalActualCompletePathMatrix948
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix
variable {N M:ℕ+}
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "DRead"=>ActualOutputDecoratedRead N M

/-- Literal old physical support of positive stored coarse links,
including both endpoints, not just one corner. -/
def firstScalarRawLinkVertices (e:Link M.val):Finset (NativeSite M.val):=
  {toNativeSite e.1,toNativeSite (advance e.1 e.2)}

def firstScalarRawLinkRead (e:Link M.val):DRead:=
  {emptyActualOutputDecoratedRead with output:=firstScalarRawLinkVertices e}

def firstScalarSeedRead (S:Finset (NativeSite M.val)):DRead:=
  {emptyActualOutputDecoratedRead with output:=S}

/-- Original raw Scl ell retained failures are all true output
Bad vertices; direct clipped face gets all its own corners.
C3/C4 retain their original existing query/owner receipt. -/
def firstFiniteScalarRawFailedSites (V:Config M.val)(v:ActualPhysicalRowScalars)
    (cutC:Paper.Lattice M):ActualOldOutputSclKey432 M→Finset (NativeSite M.val)
  | .inl (.inl (h,p))=>by
      classical
      let f:=actualOldNativeAffineRegisteredFaceEquiv432 h p
      exact if v.tc<chord (plaquetteGroup V f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1))
      then {toNativeSite f.1,toNativeSite (advance f.1 (orderedFaceAxis f.2 0)),
        toNativeSite (advance f.1 (orderedFaceAxis f.2 1)),
        toNativeSite (advance (advance f.1 (orderedFaceAxis f.2 0)) (orderedFaceAxis f.2 1))}
      else ∅
  | .inl (.inr (h,p,_,_))=>firstScalarFailedPhysicalSites432 v V cutC h p
  | .inr _=>∅

variable (rawKeep:Finset (ActualOldOutputSclKey432 M))(Jkeep:Finset (FirstDirectUnitHKey M))
variable (rawRead:ActualOldOutputSclKey432 M→List DRead)
variable (jRead:FirstDirectUnitHKey M→List DRead)
variable (V:Config M.val)(v:ActualPhysicalRowScalars)(cutC:Paper.Lattice M)

/-- All original physical raw reads, both original matched
Jcl reads, and all literal failed output seed sites. Raw
failure union does not generate a new paid seed. -/
def firstFiniteRegroupActualReadList:
    FirstFiniteRegroupKey rawKeep Jkeep→List DRead
  | .inl r=>rawRead r.1.val++
    [firstScalarSeedRead (firstFiniteScalarRawFailedSites V v cutC r.1.val)]++
      (match firstFiniteKeptMatch rawKeep Jkeep r with
      | none=>[]
      | some j=>jRead j.val)
  | .inr j=>jRead j.val

/-- Source read roles stay distinct: raw physical link read
has no repaired-field substitution; J routes use the original
coarse repair callback, with actual chart's author shift once. -/
def firstFiniteOriginalRawReads
    (physicalRead:ActualOldOutputSclKey432 M→Finset (Link M.val))
    (originalGuard:ActualOldOutputSclKey432 M→List DRead)
    (p:ActualOldOutputSclKey432 M):List DRead :=
  (physicalRead p).toList.map firstScalarRawLinkRead++originalGuard p

def firstFiniteOriginalJReads
    (readC:(Paper.Lattice M×Fin 4)→List DRead)
    (cutC:Paper.Lattice M)(j:FirstDirectUnitHKey M):List DRead :=
  firstDirectUnitFullReads (readC∘actualCenteredCoarseRead M cutC) j

/-- Registry on the actual finite regroup path, not a merely
shape-compatible callback. -/
variable (step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
variable (Ustar:Paper.GaugeField M)
variable (rawValue:ActualOldOutputSclKey432 M→ℂ)
variable (rawRoot:ActualOldOutputSclKey432 M→Slot M)
variable (rawWeight:ActualOldOutputSclKey432 M→ℝ)
variable (jWeight:FirstDirectUnitHKey M→ℝ)
variable (uf:ℂ)(hR:∀k,0≤rawWeight k)(hJ:∀k,0≤jWeight k)

def firstFiniteActualRegroupRegistry432:
    ActualPathReadRegistry432
      (firstFiniteRegroupPath step row Ustar cutC rawKeep Jkeep rawValue rawRoot rawWeight
        (firstFiniteActualJValue step row Ustar cutC) jWeight uf hR hJ) DRead :=
  fun _ _ k=>firstFiniteRegroupActualReadList rawKeep Jkeep rawRead jRead V v cutC k.val

section Complete

variable {Z:Type}
variable (R Log Reg:ActualHeldPathFamily Z (Slot M) (Slot M))
variable (rR:ActualPathReadRegistry432 R.shape DRead)
variable (rLog:ActualPathReadRegistry432 Log.shape DRead)
variable (rReg:ActualPathReadRegistry432 Reg.shape DRead)

/-- Literal original addition of dependent PathMatrix roles.
The actual regroup path registry rReg decodes its own one finite
key; never copy the old Jcl/R/Scl path index onto this sum. -/
def firstActualCompleteScalarRegistry:
    ActualPathReadRegistry432 (actualHeldPathAdd432 (actualHeldPathAdd432 R Log) Reg).shape DRead :=
  ActualPathReadRegistry432.add (ActualPathReadRegistry432.add rR rLog) rReg

variable (Graph:ActualHeldPathFamily Z (Slot M) (Slot M))
variable (rGraph:ActualPathReadRegistry432 Graph.shape DRead)
local notation "Scalar"=>actualHeldPathAdd432 (actualHeldPathAdd432 R Log) Reg
variable {Old Seed K Optional:Type}[Fintype Old][DecidableEq Old]
  [DecidableEq Seed][DecidableEq K][DecidableEq Optional]
local instance : Fintype (ActualPostGraphKey Graph.shape):=by
  letI:∀i j:Slot M,Fintype (Graph.shape.Path i j):=Graph.shape.finite
  infer_instance
local instance : Fintype (ActualClosedScalarKey Scalar.shape):=by
  letI:∀i:Slot M,Fintype (Scalar.shape.Path i i):=fun i=>Scalar.shape.finite i i
  infer_instance
local instance : DecidableEq (ActualPostGraphKey Graph.shape):=Classical.decEq _
local instance : DecidableEq (ActualClosedScalarKey Scalar.shape):=Classical.decEq _
variable (mult:ActualStageExponentKey Graph.shape Scalar.shape Old→ℕ)
variable (L:ℕ)(cutN:Paper.Lattice N)
variable (Bset:Finset Seed)(Kset:Finset K)(O:Finset Optional)
local notation "Bank"=>actualOccupiedSelectedBank mult Bset Kset O
local notation "Key"=>ActualSelectedGasKey Bank

/-- Actual original nonpost/other guard records supplied on
the NEW key roster. No old preselected component index. -/
variable (baseRead:Key→DRead)

def firstActualScalarSlotSite (cutC:Paper.Lattice M)(i:Slot M):NativeSite M.val:=
  toNativeSite ((siteEquiv M cutC).symm ((slotEquiv M).symm i).1)

def firstActualPostAnchorRead (cutC:Paper.Lattice M)(k:Key):DRead:=
  firstScalarSeedRead (match actualOldSelectedPostRoleOfKey432 Graph Scalar mult Bset Kset O k with
    | none=>∅
    | some (.inl g)=>{firstActualScalarSlotSite cutC g.1,firstActualScalarSlotSite cutC g.2.1}
    | some (.inr q)=>{firstActualScalarSlotSite cutC q.1})

def firstActualRegroupSelectedRead (cutC:Paper.Lattice M)(k:Key):DRead:=
  unionActualOutputDecoratedRead (baseRead k)
    (unionActualOutputDecoratedRead (firstActualPostAnchorRead R Log Reg Graph mult Bset Kset O cutC k)
    (actualDecoratedReadListUnion432 id
      (actualOldSelectedPostRoleReads432 Graph Scalar rGraph
        (firstActualCompleteScalarRegistry R Log Reg rR rLog rReg)
        (actualOldSelectedPostRoleOfKey432 Graph Scalar mult Bset Kset O k))))

theorem firstActualDecoratedListContains (d:List DRead)(e:DRead)(he:e∈d)
    (x:NativeSite M.val)(hx:x∈projectedDecoratedSupport N M L cutN e):
    x∈projectedDecoratedSupport N M L cutN (actualDecoratedReadListUnion432 id d):=by
  induction d with
  | nil=>simp at he
  | cons a d ih=>
    simp only [List.mem_cons] at he
    change x∈projectedDecoratedSupport N M L cutN
      (unionActualOutputDecoratedRead a (actualDecoratedReadListUnion432 id d))
    rw [actualUnionProjected_support]
    rcases he with rfl|he
    · exact Finset.mem_union_left _ hx
    · exact Finset.mem_union_right _ (ih he)

theorem firstActualPostReadContains
    (cutC:Paper.Lattice M)(k:Key)(e:DRead)
    (he:e∈actualOldSelectedPostRoleReads432 Graph Scalar rGraph
      (firstActualCompleteScalarRegistry R Log Reg rR rLog rReg)
      (actualOldSelectedPostRoleOfKey432 Graph Scalar mult Bset Kset O k))
    (x:NativeSite M.val)(hx:x∈projectedDecoratedSupport N M L cutN e):
    x∈projectedDecoratedSupport N M L cutN
      (firstActualRegroupSelectedRead R Log Reg rR rLog rReg Graph rGraph
        mult Bset Kset O baseRead cutC k):=by
  unfold firstActualRegroupSelectedRead
  rw [actualUnionProjected_support,actualUnionProjected_support]
  exact Finset.mem_union_right _ (Finset.mem_union_right _
    (firstActualDecoratedListContains L cutN _ e he x hx))

/-- A failed physical Bad source and its original mandatory seed
with the same declared site join by the literal graph criterion.
This is applied to every actual failed site, never one arbitrary
selected witness. Actual Bset includes the original mandatory
seed once; no second paid seed occurrence. -/
theorem firstActualRegroupSharedSiteJoin
    (cutC:Paper.Lattice M)(k s:Key)(x:NativeSite M.val)
    (hk:x∈projectedDecoratedSupport N M L cutN
      (firstActualRegroupSelectedRead R Log Reg rR rLog rReg Graph rGraph
        mult Bset Kset O baseRead cutC k))
    (hs:x∈projectedDecoratedSupport N M L cutN
      (firstActualRegroupSelectedRead R Log Reg rR rLog rReg Graph rGraph
        mult Bset Kset O baseRead cutC s)):
    actualPhysicalComponentOf N M L cutN Bank
      (firstActualRegroupSelectedRead R Log Reg rR rLog rReg Graph rGraph
        mult Bset Kset O baseRead cutC) k=
    actualPhysicalComponentOf N M L cutN Bank
      (firstActualRegroupSelectedRead R Log Reg rR rLog rReg Graph rGraph
        mult Bset Kset O baseRead cutC) s:=
  (actualPhysicalComponentOf_exact N M L cutN Bank _ k s).mpr
    (actualProjectedSharedRead_join N M L cutN _ k s x hk hs)

/-- Re-enter the literal original chronological local W client
on the new scalar shape and freshly compiled component. Same
raw, old, comparison, P/J, corrected W/X primitive arguments;
only scalar regroup shape/structural graph has changed. -/
open XuGap.ActualWickOrderedRecords851
variable (cutC:Paper.Lattice M)
local notation "NewRead"=>firstActualRegroupSelectedRead R Log Reg rR rLog rReg
  Graph rGraph mult Bset Kset O baseRead cutC
variable (c:ActualPhysicalComponent N M L cutN Bank NewRead)
variable (raw:Z→Paper.Grassmann N)(old:Z→InheritedPhysicalExt N)
variable (comparison:Z→List (List (PhysicalComparisonTerm (Slot N))))
variable (Pplus J Pc Pminus P M0 Mc:ActualHeldPathFamily Z (Slot N) (Slot N))
variable (Ep:ActualHeldPathFamily Z (Slot M) (Slot N))
variable (Eh:ActualHeldPathFamily Z (Slot N) (Slot M))

def firstActualRegroupChronologicalW (h:ℝ):=
  actualChronologicalHeldW Graph Scalar mult L cutN Bset Kset O NewRead c
    raw old comparison Pplus J Pc Pminus P M0 Mc Ep Eh h

end Complete
end Step17Source.Occupied.Marked.OlderReferenceFirst
