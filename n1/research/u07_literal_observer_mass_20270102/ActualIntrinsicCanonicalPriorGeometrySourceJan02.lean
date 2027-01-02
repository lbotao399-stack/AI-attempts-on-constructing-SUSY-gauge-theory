import ActualIntrinsicLocalPriorRemoteRecipeJan02
import ActualHistoricalPhysicalCoverMetricJan02
import ActualPresentIntrinsicPriorJan02

/-! Actual local E geometry and source legality from the
literal previous emitted physical label roster. Same
connected fine cover count, projected stored anchor,
first basis physical sites and complete ordered path reads
as original master. No free geometry callback. The actual
lift/no-winding rectangle containment remains a numerical
source receipt, not implied by this geometric formula. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "NS"=>Slot M.val
local notation "FS"=>Slot N.val
local notation "Read"=>OldPhysicalRead (N:=N)(M:=M)
local notation "Bs"=>Finset (SignedSlot FS)
variable {E K Optional Owner Mark Q PriorRead:Type}
  [Fintype E][DecidableEq E][DecidableEq K][DecidableEq Optional][DecidableEq Owner]
  [DecidableEq Q][DecidableEq Mark]
variable [LinearOrder NS][LinearOrder (SignedSlot NS)][DecidableEq NS]
variable (D SL:PathMatrix NS NS)
local instance : Fintype (ActualPostGraphKey D):=by
  letI:∀i j:NS,Fintype (D.Path i j):=D.finite i j
  infer_instance
local instance : Fintype (ActualClosedScalarKey SL):=by
  letI:∀i:NS,Fintype (SL.Path i i):=fun i=>SL.finite i i
  infer_instance
local instance : DecidableEq (ActualPostGraphKey D):=Classical.decEq _
local instance : DecidableEq (ActualClosedScalarKey SL):=Classical.decEq _
variable (mult:ActualStageExponentKey D SL E→ℕ)
variable (Bset:Finset Owner)(Kset:Finset K)(O:Finset Optional)
local notation "Bank"=>actualOccupiedSelectedBank mult Bset Kset O
local notation "Key"=>ActualSelectedGasKey Bank
local notation "Role"=>ActualOldComponentInheritedRole432 (K:=K)(Optional:=Optional) D SL mult
variable (keys:List Key)
local notation "Roles"=>keys.filterMap (actualOldComponentInheritedRole432 D SL mult Bset Kset O)
variable (cs:List (Finset Mark×Finset Mark))(bs:List (Bs×Bs))

/-- Literal actual local first records from the decoded
original basis/marked chain. The displayed ordinal is a
LOCAL diagnostic ordinal; geometry and prior read depend
on its actual role, basis and mark subset, not its original
outside full-chain numbering. -/
def actualIntrinsicLocalPriorFirstRecordsJan02(k:Key):List (ℕ×Bs×Finset Mark):=by
  classical
  exact if hc:cs.length=Roles.length then
    if hb:bs.length=Roles.length then
      (List.finRange Roles.length).filterMap (fun i=>
        if actualOldComponentInheritedRole432 D SL mult Bset Kset O k=some (Roles.get i)
          then some (i.val,(bs.get (Fin.cast hb.symm i)).1,(cs.get (Fin.cast hc.symm i)).1)
          else none)
    else []
  else []

variable (L:ℕ)(r y:ℝ)
/-- The actual six physical read anchor alternatives,
identical to the original fresh master. No reverse read
from a numerical value or extra repeated seed-query halo. -/
def actualIntrinsicLocalReadAnchorsJan02(e:Read):Finset (NativeSite M.val):=
  match e with
  | .raw l | .column l | .incoming l=>
    (actualOldPhysicalLinkEndpoints432 ({l}:Finset (Link N.val))).image
      (nativeCenteredParent (m:=M.val) L)
  | .coarse l=>(actualOldPhysicalLinkEndpoints432 ({l}:Finset (Link M.val))).image toNativeSite
  | .fineSite x=>{nativeCenteredParent (m:=M.val) L x}
  | .coarseSite x=>{toNativeSite x}

variable (priorShape:ActualExplicitPriorEmissionShapeJan02 Q E K Mark PriorRead)
variable (priorQSupport:Q→Finset (Site N.val))(priorEAnchor:E→Site N.val)

def actualIntrinsicLocalPriorPresentEJan02:Finset E:=
  (priorShape.keys.filterMap (fun q=>match priorShape.emission q with
    | .inl e=>some e | .inr _=>none)).toFinset

def actualIntrinsicLocalPriorPresentKJan02:Finset K:=
  (priorShape.keys.filterMap (fun q=>match priorShape.emission q with
    | .inl _=>none | .inr k=>some k)).toFinset

def actualIntrinsicLocalGroupedESupportJan02(e:E):Finset (Site N.val):=
  ((priorShape.keys.filter (fun q=>decide (priorShape.emission q=.inl e))).toFinset).biUnion priorQSupport

/-- The exact original per-key source legality from actual
present prior labels and original selected role membership.
No arbitrary physical admission callback, no nonzero test. -/
def actualIntrinsicLocalGeneratedSourceLegalJan02(k:Key)(_u:Unit)(_rs:List Read):Prop:=
  match k.val with
  | .inl o=>o∈Bset
  | .inr (.inl q)=>q∈Kset∧q∈actualIntrinsicLocalPriorPresentKJan02 priorShape
  | .inr (.inr (.inl q))=>q∈O
  | .inr (.inr (.inr ⟨e,i⟩))=>i.val<mult e∧
    match e with
    | .inl e=>e∈actualIntrinsicLocalPriorPresentEJan02 priorShape
    | .inr _=>True

theorem actualIntrinsicLocalGeneratedSourceLegalExactJan02
    (hK:Kset⊆actualIntrinsicLocalPriorPresentKJan02 priorShape)
    (hE:∀e:E,0<mult (.inl e)→e∈actualIntrinsicLocalPriorPresentEJan02 priorShape)
    (k:Key)(u:Unit)(rs:List Read):
    actualIntrinsicLocalGeneratedSourceLegalJan02 D SL mult Bset Kset O priorShape k u rs:=by
  classical
  rcases k with ⟨k,hk⟩
  rcases k with o|⟨k|⟨q|⟨e,i⟩⟩⟩
  · simpa [actualIntrinsicLocalGeneratedSourceLegalJan02,actualOccupiedSelectedBank,actualGasSelectedBank] using hk
  · have h:k∈Kset:=by simpa [actualOccupiedSelectedBank,actualGasSelectedBank] using hk
    exact ⟨h,hK h⟩
  · simpa [actualIntrinsicLocalGeneratedSourceLegalJan02,actualOccupiedSelectedBank,actualGasSelectedBank] using hk
  · cases e with
    | inl e=>exact ⟨i.isLt,hE e (Nat.zero_lt_of_lt i.isLt)⟩
    | inr _=>exact ⟨i.isLt,trivial⟩

variable (geometryReads:Key→List Read)
/-- Same original local E lifted geometry source as fresh
master, before any remote test. The historical d_Mf is the
actual previous measured connected support cover number
at b(y), not a different metric or selected path length.
Original E numerical source remains the full actual grouped
q coefficient at its original support/anchor. -/
def actualIntrinsicLocalELiftFromOriginalJan02(k:Key):ActualIntrinsicELiftSourceJan02 (M:=M):=by
  classical
  exact match k.val with
  | .inr (.inr (.inr ⟨.inl e,_⟩))=>
    let X:=actualIntrinsicLocalGroupedESupportJan02 priorShape priorQSupport e
    let bFine:=Nat.ceil ((Real.log y)^2)
    let d:ℕ:=actualHistoricalPhysicalCoverNumberJan02 bFine X
    let root:=nativeCenteredParent (m:=M.val) L (priorEAnchor e)
    let first:=actualIntrinsicLocalPriorFirstRecordsJan02 D SL mult Bset Kset O keys cs bs k
    let slots:Finset (Site N.val):=(first.flatMap
      (fun a=>a.2.1.toList.map (fun b=>(actualOldComparisonUnderlyingCoord432 b).1))).toFinset
    let anchors:=((X∪slots).image (nativeCenteredParent (m:=M.val) L))∪
      (geometryReads k).toFinset.biUnion (actualIntrinsicLocalReadAnchorsJan02 (N:=N)(M:=M) L)
    {root:=root,fineCoverDiameter:=d,nonneg:=by positivity,
      extraStencil:=anchors.biUnion (fun x=>Finset.univ.filter (fun z=>dist x z≤r))}
  | _=>{root:=0,fineCoverDiameter:=0,nonneg:=le_rfl,extraStencil:=∅}

theorem actualIntrinsicLocalELiftCoverExactJan02(k:Key)(e:E)(j:Fin (mult (.inl e)))
    (hk:k.val=.inr (.inr (.inr ⟨.inl e,j⟩))):
    (actualIntrinsicLocalELiftFromOriginalJan02 D SL mult Bset Kset O keys cs bs L r y
      priorShape priorQSupport priorEAnchor geometryReads k).fineCoverDiameter=
      (actualHistoricalPhysicalCoverNumberJan02 (Nat.ceil ((Real.log y)^2))
        (actualIntrinsicLocalGroupedESupportJan02 priorShape priorQSupport e):ℝ) :=by
  unfold actualIntrinsicLocalELiftFromOriginalJan02
  rw [hk]

end
end Step17Source.Occupied.Marked
