import ActualIntrinsicLocalWholeSiteGeometryJan02
import ActualExplicitPriorGuardUsedRecipeJan02
import ActualExplicitRareRoleVariantsJan02
import ActualExplicitGlobalGuardPacketsJan02

/-! Exact original local CompleteRemote and prior guard recipe
on the reconstructed actual finite numbered bank. The actual
prior lifted support geometry is fixed by its emitted source;
it is not inferred from a numerical coefficient or from an
outside admitted completion. Source candidate. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedAffineMask851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualRepairReferenceCell851 XuGap.ActualOrdinaryProjectedComponentWindow851
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {N M:ℕ+}{E K Ticket Owner Seed I:Type}
 [Fintype E][DecidableEq E][DecidableEq K][DecidableEq Ticket][DecidableEq Owner]
 [Fintype Seed][Fintype I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "NS"=>Slot M.val
local notation "Read"=>OldPhysicalRead (N:=N)(M:=M)
variable [LinearOrder NS][LinearOrder (SignedSlot NS)][DecidableEq NS]
variable (D SLog:PathMatrix NS NS)
local instance : Fintype (ActualPostGraphKey D):=by
  letI:∀i j:NS,Fintype (D.Path i j):=D.finite i j
  infer_instance
local instance : Fintype (ActualClosedScalarKey SLog):=by
  letI:∀i:NS,Fintype (SLog.Path i i):=fun i=>SLog.finite i i
  infer_instance
local instance : DecidableEq (ActualPostGraphKey D):=Classical.decEq _
local instance : DecidableEq (ActualClosedScalarKey SLog):=Classical.decEq _
variable (mult:ActualStageExponentKey D SLog E→ℕ)
variable (Bset:Finset Owner)(Kset:Finset K)(O:Finset Ticket)
local notation "Bank"=>actualOccupiedSelectedBank mult Bset Kset O
local notation "Key"=>ActualSelectedGasKey Bank
local notation "Copy"=>Σe:E,Fin(mult (.inl e))
variable (keys:List Key)
variable (L:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
variable (w:Windows I (Link N.val×Fin 3))
variable (RF:ActualOldRHSRepairInstruction432 (n:=N.val))
variable (RC:ActualOldRHSRepairInstruction432 (n:=M.val))
variable (forest:ActualAuxiliaryForestPaths N.val)
variable (xiF:Link N.val→Finset (NativeSite N.val))
variable (xiC:Link M.val→Finset (NativeSite M.val))
variable (cF cC:ℕ)
variable (geometryReads orbitReads priorReads:Key→List Read)
variable (physicalSupport:Key→Finset (Site N.val))
variable (intrinsicRaw:Key→Finset (Link N.val))

/-- True local per-key original complete numerical argument
source, and separate structural orbit registration. -/
def actualIntrinsicPriorRawAtJan02(k:Key):Finset (Link N.val):=
  actualExplicitPriorOwnerFullRawJan02 RF forest priorReads geometryReads
    physicalSupport intrinsicRaw k

def actualIntrinsicPriorOrbitRawAtJan02(k:Key):Finset (Link N.val):=
  actualExplicitPriorOwnerFullRawJan02 RF forest priorReads
    (fun k=>geometryReads k++orbitReads k) physicalSupport intrinsicRaw k

def actualIntrinsicEKeysJan02(e:Copy):Finset Key:=by
  classical
  exact keys.toFinset.filter (fun k=>
    actualOldComponentInheritedRole432 D SLog mult Bset Kset O k=some (.inl e))

def actualIntrinsicKKeysJan02(q:K):Finset Key:=by
  classical
  exact keys.toFinset.filter (fun k=>
    actualOldComponentInheritedRole432 D SLog mult Bset Kset O k=some (.inr (.inr q)))

local notation "Ekeys"=>actualIntrinsicEKeysJan02 D SLog mult Bset Kset O keys
local notation "Kkeys"=>actualIntrinsicKKeysJan02 D SLog mult Bset Kset O keys
local notation "rawAt"=>actualIntrinsicPriorRawAtJan02 RF forest priorReads geometryReads physicalSupport intrinsicRaw
local notation "orbitAt"=>actualIntrinsicPriorOrbitRawAtJan02 RF forest priorReads geometryReads orbitReads physicalSupport intrinsicRaw

def actualIntrinsicEFullRawJan02(e:Copy):Finset (Link N.val):=
  (Ekeys e).biUnion rawAt

def actualIntrinsicEOrbitRawJan02(e:Copy):Finset (Link N.val):=
  (Ekeys e).biUnion orbitAt

def actualIntrinsicKFullRawJan02(q:K):Finset (Link N.val):=
  (Kkeys q).biUnion rawAt

local notation "FullRaw"=>actualIntrinsicEFullRawJan02 D SLog mult Bset Kset O keys
  RF forest priorReads geometryReads physicalSupport intrinsicRaw
local notation "OrbitRaw"=>actualIntrinsicEOrbitRawJan02 D SLog mult Bset Kset O keys
  RF forest priorReads geometryReads orbitReads physicalSupport intrinsicRaw

/-- Same original projected own stencil including actual
repair/ξ and own current windows before the H600 expansion.
Extra seed-query halos are not fed back as numerical U
arguments. -/
def actualIntrinsicEProjectedStencilJan02(k:Key):Finset (NativeSite M.val):=
  let rs:=geometryReads k
  let rr:=actualOldRHSCompleteFineRawRead432 RF forest rs (intrinsicRaw k)
  let cr:=actualOldRHSCompleteCoarseRawRead432 RC L rs ∅
  let B:ActualOrdinaryDecoratedRead N.val M.val:=
    {base:=physicalSupport k,paths:=[],slots:=∅,comparisonDeletedSlots:=∅,
      positiveTests:=∅,negativeTests:=∅,priorityReads:=∅,repairReads:=∅,tagLawReads:=∅,
      windowReads:=((actualOldComponentCoordinates432 w rr ∅).biUnion w.patch).image
        (fun a=>a.1.1),frozenReads:=∅,outputSupport:=∅}
  ordinaryOutputCompleteSupport L
    (actualRHSDecorateOwnerWithMargin RF RC forest L rs rr cr xiF xiC cF cC B)

/-- Literal immutable original lifted E geometry fields.
A caller must provide the actual measured fine-cover source,
including its true lift/no-winding receipt; a torus distance
or a chosen graph support alone does not pay that receipt. -/
structure ActualIntrinsicELiftSourceJan02 where
  root:NativeSite M.val
  fineCoverDiameter:ℝ
  nonneg:0≤fineCoverDiameter
  extraStencil:Finset (NativeSite M.val)

variable (geom:Key→ActualIntrinsicELiftSourceJan02 (M:=M))
variable (ESupport:Copy→Finset (Site N.val))
variable (KSupport KFlags:K→Finset (Site N.val))
variable (hK:∀q,KFlags q⊆KSupport q)
variable (CE:ℝ)

/-- Actual original local pre-remote geometry: d_Mf(X_i)^3≤L,
common lifted rectangular root radius C_E r(1+d_Mf/L), all
actual physical original non-tree links, and original projected
stencil. The true CompleteRemote donor adds its full H600 and
nested seed test, not a guessed short yes/no. -/
def actualIntrinsicLocalRemoteRosterJan02:
    ActualOldWholeSiteRemoteRead432 (N:=N)(M:=M) (fun e:E=>mult (.inl e)) where
  stencil e:=(Ekeys e).biUnion (fun k=>(geom k).extraStencil∪
    actualIntrinsicEProjectedStencilJan02 L w RF RC forest xiF xiC cF cC geometryReads physicalSupport intrinsicRaw k)
    ∪ ((ESupport e).image (nativeCenteredParent (m:=M.val) L))
  short e:=by classical exact decide (∀k∈Ekeys e,(geom k).fineCoverDiameter^3≤(L:ℝ))
  rectangle e:=(Ekeys e).biUnion (fun k=>Finset.univ.filter
    (fun y=>dist y (geom k).root≤CE*r*(1+(geom k).fineCoverDiameter/L)))
  nonTree e:=(FullRaw e).filter (fun e=>tree e=false)

def actualIntrinsicLocalCompanionArgsJan02(e:Copy):List (Link N.val):=
  ((FullRaw e).filter (fun e=>actualActiveLink sites L r tree e=true)).toList

/-- Original K hard arguments are selected on the exact
physical K source (including actual flag support). -/
def actualIntrinsicLocalBaseRecipeJan02:
    ActualExplicitPriorGuardRecipeJan02 (N:=N)(K:=K) (fun e:E=>mult (.inl e)) where
  ESupport:=ESupport
  Ehard:=fun _=>∅
  Eint:=fun _=>∅
  remote:=fun _=>false
  variant:=fun _=>.raw
  valid:=by intro e;simp [actualOldOccupiedEVariantValid432]
  KSupport:=KSupport
  KFlags:=KFlags
  KFlagsSub:=hK
  Khard:=fun q=>(actualIntrinsicKFullRawJan02 D SLog mult Bset Kset O keys RF forest
    priorReads geometryReads physicalSupport intrinsicRaw q).filter
      (fun e=>actualActiveLink sites L r tree e=true)

/-- Sole raw on failed CompleteRemote, principal or one true
original ordered active argument on success. The actual
stored static code is checked against freshly reconstructed
local remote and list length. A malformed code never counts
as an additional identity contribution. -/
section Complete
variable (R:ActualExplicitPriorGuardRecipeJan02 (N:=N)(K:=K) (fun e:E=>mult (.inl e)))
variable (remoteRoster:ActualOldWholeSiteRemoteRead432 (N:=N)(M:=M) (fun e:E=>mult (.inl e)))
variable (raw orbitRaw:Copy→Finset (Link N.val))
local notation "remote" e=>actualOldWholeSiteCompleteRemote432 L sites r tree
  (explicitWholeSiteFullRemoteRosterJan02 (fun a:E=>mult (.inl a)) tree remoteRoster raw) e
local notation "args" e=>((raw e).filter (fun a=>actualActiveLink sites L r tree a=true)).toList
def actualIntrinsicLocalEAlternativeJan02(e:Copy)(c:Bool×Option ℕ):
    Option (ActualExplicitEAlternativeJan02 (remote e) (args e).length):=by
  classical
  exact if h:∀i,c.2=some i→remote e=true∧i<(args e).length then
    let v:=actualExplicitEAlternativeFromOrdinalJan02 (remote e) (args e).length c.2 h
    if actualExplicitEAlternativeCompanionJan02 (remote e) (args e).length v=c.1
    then some v else none else none

variable (choice:∀e:Copy,ActualExplicitEAlternativeJan02 (remote e) (args e).length)
local notation "companion"=>fun e:Copy=>actualExplicitEAlternativeCompanionJan02
  (remote e) (args e).length (choice e)
local notation "Whole"=>explicitWholeSiteRecipeJan02 (fun e:E=>mult (.inl e)) R L sites r tree
  remoteRoster companion raw

/-- The exact original guard as reconstructed from actual
physical local roster and selected rare ordinal, preserving
numerical physical FullRaw versus orbit registration. Its
equality to the static leaf's stored guard is a source
presence test, not a new freely selectable numerical guard. -/
def actualIntrinsicLocalRecomputedGuardJan02(k:Key):
    ActualExplicitLocalGuardTraceJan02 (Site N.val) (Link N.val):=
  match actualOldComponentInheritedRole432 D SLog mult Bset Kset O k with
  | some (.inl e)=>.E (Whole.ESupport e) (Whole.Ehard e) (Whole.Eint e)
    (Whole.remote e) (Whole.variant e) (raw e) (orbitRaw e)
    (actualOldWholeSiteActualRegularInputs432 L sites r tree orbitRaw e) (args e)
  | some (.inr (.inr q))=>.K (Whole.KSupport q) (Whole.KFlags q) (Whole.Khard q)
  | _=>.none

end Complete

end
end Step17Source.Occupied.Marked
