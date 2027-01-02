import ActualOldRegisteredPhysicalBranchFromWholeSite432
import B7ActualOldWholeSiteActualBranchAdmission432
import ActualOldWholeSiteTensorDecorationResolution432

/-! Actual complete original whole-site admission and
coordinate-resolution source. A branch's eligibility is not
an arbitrary predicate depending on numerical chart fields.
The genuine numbered whole-site tensor record (including
all true paths/guards) and its actual physical coordinate
resolution supply the old exact prior-owner admission.
The remaining original other constraints stay explicit.
Source-only native. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRecordPathAssignments851
  XuGap.ActualPathMatrixWickRead851 XuGap.ActualGeneratedSeedGeometry851
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
variable {N M:ℕ+}{Owner Read:Type}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [Fintype (Slot N.val)][Fintype (Slot M.val)]
variable {n:ℕ}(key:Fin n↪ActualSlots (Slot N.val))
variable (OP:PathMatrix (ActualSlots (Slot N.val)) (SignedSlot (Slot M.val)))
variable (CP:PathMatrix (ActualSlots (Slot N.val)) (ActualSlots (Slot N.val)))
variable (o:ActualPathReadRegistry432 OP Read)(p:ActualPathReadRegistry432 CP Read)
variable (d:ActualPhysicalAssignment key OP CP)

/-- Literal whole-site tensor record and true coordinate
resolution of THIS actual numbered branch. Different tensor
legs at same site remain distinct. Remaining original physical
constraints are carried once as other, not inferred from
coefficient nonzero. -/
structure ActualExplicitWholeSiteAdmissionPacketJan02 where
  Leg:Type
  finiteLeg:Fintype Leg
  decLeg:DecidableEq Leg
  OGeom PGeom:Type
  tensor:ActualOldWholeSiteTensorRecord432 N.val M.val Leg Owner OGeom PGeom Read
  resolution:letI:=finiteLeg;letI:=decLeg
    ActualOldWholeSiteTensorResolution432 tensor key OP CP o p d
  other:Prop

variable {G E Seed K Optional:Type}[Fintype G][DecidableEq G]
  [Fintype E][DecidableEq E][DecidableEq Seed][DecidableEq K][DecidableEq Optional]
variable (D SLog:PathMatrix G G)
local instance : Fintype (ActualPostGraphKey D):=by
  letI:∀i j:G,Fintype (D.Path i j):=D.finite i j
  infer_instance
local instance : Fintype (ActualClosedScalarKey SLog):=by
  letI:∀i:G,Fintype (SLog.Path i i):=fun i=>SLog.finite i i
  infer_instance
local instance : DecidableEq (ActualPostGraphKey D):=Classical.decEq _
local instance : DecidableEq (ActualClosedScalarKey SLog):=Classical.decEq _
variable (mult:ActualStageExponentKey D SLog E→ℕ)
variable (Bset:Finset Seed)(Kset:Finset K)(O:Finset Optional)
local notation "Bank"=>actualOccupiedSelectedBank mult Bset Kset O
local notation "Key"=>ActualSelectedGasKey Bank
variable (keys:List Key)
variable (P:ActualExplicitWholeSiteAdmissionPacketJan02 (Owner:=Key) key OP CP o p d)
local instance : Fintype P.Leg:=P.finiteLeg
local instance : DecidableEq P.Leg:=P.decLeg

/-- EXACT old fixed whole-site admission, including genuine
zero-leg E/K owners and actual other branch constraints. -/
def actualExplicitWholeSiteAdmissionJan02:Prop:=
  actualOldFixedWholeSiteBranchAdmitted432 D SLog mult Bset Kset O keys P.tensor P.other

/-- Actual complete whole-site owner reads: the original
guard list is present even for zero resolved legs, followed
by every ordered resolved tensor leg belonging to this key.
Use the actual resolution's leg bijection, not an inferred
coordinate-to-tensor matching. -/
def actualExplicitWholeSiteOwnerReadsJan02(k:Key):List Read:=
  P.tensor.guardReads k++
    ((List.finRange n).filter (fun i=>P.tensor.owner (P.resolution.leg i)=k)).flatMap
      (fun i=>P.tensor.ownReads (P.resolution.leg i))

theorem actualExplicitWholeSiteGuardReadMemJan02(k:Key)(v:Read)
    (h:v∈P.tensor.guardReads k):
    v∈actualExplicitWholeSiteOwnerReadsJan02 key OP CP o p d D SLog mult Bset Kset O P k:=
  List.mem_append_left _ h

theorem actualExplicitWholeSiteLegReadMemJan02(k:Key)(i:P.Leg)(v:Read)
    (hi:P.tensor.owner i=k)(hv:v∈P.tensor.ownReads i):
    v∈actualExplicitWholeSiteOwnerReadsJan02 key OP CP o p d D SLog mult Bset Kset O P k:=by
  let j:=P.resolution.leg.symm i
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  exact ⟨j,by simp [j,hi],by simpa [j] using hv⟩

/-- The actual native guard-owner roster is an exact filter of
original globally ordered keys, so restricting to any actual
component is intersection, not another eligibility decision. -/
theorem actualExplicitPriorGuardRosterFiberJan02 (S:Finset Key):
    actualOldPregraphPriorGuardOwnerRoster432 D SLog mult Bset Kset O
      (keys.filter (fun k=>k∈S))=
    (actualOldPregraphPriorGuardOwnerRoster432 D SLog mult Bset Kset O keys).filter
      (fun k=>k∈S):=by
  classical
  ext k
  simp [actualOldPregraphPriorGuardOwnerRoster432,Finset.mem_filter,List.mem_toFinset,
    List.mem_filter,and_assoc,and_left_comm]

/-- The actual fixed tensor admission factors into the original
complete matching, all owner eligibility (including zero-leg)
on its true component fibers, and the remaining other source.
No assertion that arbitrary other is a local product. -/
variable {Γ:Type}(component:Key→Γ)
def actualExplicitWholeSiteFiberEligibleJan02(c:Γ):Prop:=
  (∀i:P.Leg,component (P.tensor.owner i)=c→P.tensor.actualEligible (P.tensor.owner i)) ∧
  (∀o∈actualOldPregraphPriorGuardOwnerRoster432 D SLog mult Bset Kset O keys,
    component o=c→P.tensor.actualEligible o)

theorem actualExplicitWholeSiteAdmissionFiberIffJan02:
    actualExplicitWholeSiteAdmissionJan02 key OP CP o p d D SLog mult Bset Kset O keys P↔
      P.tensor.jointMatching ∧ (∀c,actualExplicitWholeSiteFiberEligibleJan02 key OP CP o p d
        D SLog mult Bset Kset O keys P component c) ∧ P.other:=by
  unfold actualExplicitWholeSiteAdmissionJan02 actualOldFixedWholeSiteBranchAdmitted432
    actualOldPregraphWholeSiteAllPriorOwners432 ActualOldWholeSiteAllPriorOwners432.admitted
    ActualOldWholeSiteTensorRecord432.admitted actualExplicitWholeSiteFiberEligibleJan02
  constructor
  · rintro ⟨⟨⟨hm,hl⟩,hp⟩,ho⟩
    exact ⟨hm,fun c=>⟨fun i _=>hl i,fun o ho _=>hp o ho⟩,ho⟩
  · rintro ⟨hm,hc,ho⟩
    exact ⟨⟨⟨hm,fun i=>(hc (component (P.tensor.owner i))).1 i rfl⟩,
      fun o ho=>(hc (component o)).2 o ho rfl⟩,ho⟩

end Step17Source.Occupied.Marked
