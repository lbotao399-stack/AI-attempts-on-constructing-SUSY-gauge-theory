import XuGap.ActualFiniteSU2OverlapU01
import n1.research.u07_literal_observer_mass_20270102.ActualLiteralBondTagCore
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Union
import Mathlib.Tactic

/-! Literal actual signed native stored-route and GoodBond/MID
comparison, before whole raw predictor/field source. Both actual
physical roots are the original fineCenter at bond endpoints;
the equality uses no extra relation between them. Finite tag and
path bodies from immutable original source, namespace-isolated. -/
namespace U07ActualGoodBondMIDCore
open XuGap.ActualFiniteSU2OverlapU01 U07ActualLiteralBondTagCore
noncomputable section
variable {n:ℕ}[NeZero n]
def retreat (x : Site n) (mu : Fin 4) : Site n :=
  (if mu=0 then x.1-1 else x.1,
   if mu=1 then x.2.1-1 else x.2.1,
   if mu=2 then x.2.2.1-1 else x.2.2.1,
   if mu=3 then x.2.2.2-1 else x.2.2.2)

abbrev Step := Sum (Fin 4) (Fin 4)

def stepEnd (x : Site n) : Step → Site n
  | .inl j => advance x j
  | .inr j => retreat x j

def endSigned (x : Site n) : List Step → Site n
  | [] => x
  | s::p => endSigned (stepEnd x s) p

def axisRoute (j:Fin 4)(z:ℤ):List Step:=
  List.replicate z.natAbs (if z<0 then Sum.inr j else Sum.inl j)

def canonicalRoute (z:LiftVector):List Step:=
  axisRoute 0 (z 0)++axisRoute 1 (z 1)++axisRoute 2 (z 2)++axisRoute 3 (z 3)

abbrev FrameOrder:=Equiv.Perm (Fin 4)

def actualOrderedLiftRoute (σ:FrameOrder)(z:LiftVector):List Step:=
  axisRoute (σ 0) (z (σ 0))++axisRoute (σ 1) (z (σ 1))++
  axisRoute (σ 2) (z (σ 2))++axisRoute (σ 3) (z (σ 3))

def stepStoredLink (x:Site n):Step→Link n
  | .inl j=>(x,j)
  | .inr j=>(retreat x j,j)

def actualRouteReads (x:Site n):List Step→List (Link n)
  | []=>[]
  | s::p=>stepStoredLink x s::actualRouteReads (stepEnd x s) p


variable {I:Type}[Fintype I]
def actualAllOrderPreliminaryReads (root:Site n)(lift:I→LiftVector):Finset (Link n):=
  Finset.univ.biUnion (fun x:I=>Finset.univ.biUnion
    (fun σ:FrameOrder=>(actualRouteReads root (actualOrderedLiftRoute σ (lift x))).toFinset))

def actualAllOrderPairReads (root:Site n)(lift:I→LiftVector):Finset (Link n):=
  Finset.univ.biUnion (fun x:I=>Finset.univ.biUnion (fun u:I=>Finset.univ.biUnion
    (fun π:FrameOrder=>(actualRouteReads (endSigned root (canonicalRoute (lift x)))
       (actualOrderedLiftRoute π (lift u-lift x))).toFinset)))


def actualFrameAllOrderTestReads (root:Site n)(lift:I→LiftVector):Finset (Link n):=
  actualAllOrderPreliminaryReads root lift∪actualAllOrderPairReads root lift

theorem actualAllOrderPairLinkMem (root:Site n)(lift:I→LiftVector)
    (x u:I)(π:FrameOrder)(l:Link n)
    (hl:l∈actualRouteReads (endSigned root (canonicalRoute (lift x)))
        (actualOrderedLiftRoute π (lift u-lift x))):
    l∈actualFrameAllOrderTestReads root lift:=by
  classical
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,
    Finset.mem_biUnion.mpr ⟨u,Finset.mem_univ _,Finset.mem_biUnion.mpr
      ⟨π,Finset.mem_univ _,List.mem_toFinset.mpr hl⟩⟩⟩)


def actualFirstProtectedCompleteMidReads432
    (rootL rootR:Site n)(lift:I→LiftVector)(L J:ℕ)(axis:Fin 4):Finset (Link n):=
  (actualFrameAllOrderTestReads rootL lift∪actualFrameAllOrderTestReads rootR lift)∪
    (Finset.univ.biUnion (fun d:ActualFirstVariableOffsetChoice L J=>
      (actualRouteReads (endSigned rootL
        (canonicalRoute (actualFirstVariableOffset L J d)))
        (List.replicate L (.inl axis))).toFinset))

section LiteralRaw
variable (L J:ℕ)
local notation "Label"=>ActualOldNativeT0Label432 L J
local notation "lift"=>actualOldNativeT0Lift432 L J
local notation "r0"=>actualOldNativeT0Root432 L J
local notation "member"=>actualOldNativeT0Member432 L J
local notation "Tag"=>ActualOldNativeT0BondTag432 L J

/-- Literal raw shared-site geometry (original site/root,
pair path and root path), specialized to the actual T0.
The rooted native site is the known physical fineCenter;
all signs remain in the original ordered route. -/
def rawSite(root:Site n)(i:Label):Site n:=
  endSigned root (canonicalRoute (lift i))
def rawPairPath(i j:Label)(o:FrameOrder):List Step:=
  actualOrderedLiftRoute o (lift j-lift i)
def rawRootPath(i:Label)(o:FrameOrder):List Step:=
  actualOrderedLiftRoute o (lift i)

def rawGoodSiteReads(root:Site n):Finset (Link n):=
  (Finset.univ.biUnion (fun p:Label×Label×FrameOrder=>
    (actualRouteReads (rawSite L J root p.1) (rawPairPath L J p.1 p.2.1 p.2.2)).toFinset)) ∪
  (Finset.univ.biUnion (fun p:Label×FrameOrder=>
    (actualRouteReads (rawSite L J root r0) (rawRootPath L J p.1 p.2)).toFinset))

def rawGoodBondReads(rootL rootR:Site n)(axis:Fin 4):Finset (Link n):=
  (rawGoodSiteReads L J rootL∪rawGoodSiteReads L J rootR)∪
    (Finset.univ.biUnion (fun j:Tag=>
      (actualRouteReads (rawSite L J rootL j.val)
        (List.replicate L (.inl axis))).toFinset))

theorem rawRootSiteEq(root:Site n):rawSite L J root r0=root:=by
  unfold rawSite
  rw [actualOldNativeT0RootLift432]
  simp [canonicalRoute,axisRoute,endSigned]

/-- Exact raw GoodSite support equals original protected
all-order preliminary and pair support. -/
theorem rawGoodSiteEq(root:Site n):
    rawGoodSiteReads L J root=actualFrameAllOrderTestReads root lift:=by
  classical
  ext l
  simp only [rawGoodSiteReads,actualFrameAllOrderTestReads,actualAllOrderPreliminaryReads,
    actualAllOrderPairReads,Finset.mem_union,Finset.mem_biUnion,Finset.mem_univ,true_and]
  constructor
  · rintro (⟨⟨i,j,o⟩,h⟩|⟨⟨i,o⟩,h⟩)
    · exact Or.inr ⟨i,j,o,h⟩
    · apply Or.inl
      refine ⟨i,o,?_⟩
      rwa [rawRootSiteEq] at h
  · rintro (⟨i,o,h⟩|⟨i,j,o,h⟩)
    · apply Or.inr
      refine ⟨(i,o),?_⟩
      rw [rawRootSiteEq]
      exact h
    · exact Or.inl ⟨(i,j,o),h⟩

/-- Exact raw GoodBond support equals original protected
MID support. Membership in the raw Tag image subtype
and literal offset map produce BOTH inclusions; no
surjectivity on an unrelated roster. -/
theorem rawGoodBondEq(rootL rootR:Site n)(axis:Fin 4):
    rawGoodBondReads L J rootL rootR axis=
      actualFirstProtectedCompleteMidReads432 rootL rootR lift L J axis:=by
  classical
  unfold rawGoodBondReads actualFirstProtectedCompleteMidReads432
  rw [rawGoodSiteEq,rawGoodSiteEq]
  congr 1
  ext l
  simp only [Finset.mem_biUnion,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨d,hd⟩:=j.property
    refine ⟨d,?_⟩
    change l∈(actualRouteReads (endSigned rootL (canonicalRoute (lift j.val)))
      (List.replicate L (.inl axis))).toFinset at hj
    rwa [←hd,actualOldNativeT0MemberLift432] at hj
  · rintro ⟨d,hd⟩
    refine ⟨actualOldNativeT0BondDecode432 L J d,?_⟩
    change l∈(actualRouteReads (endSigned rootL (canonicalRoute
      (lift (actualOldNativeT0BondDecode432 L J d).val))) (List.replicate L (.inl axis))).toFinset
    rw [actualOldNativeT0BondDecodeMember432,actualOldNativeT0MemberLift432]
    exact hd

/-- Actual fixed-tag axial fallback from its arbitrary
original member/order to a requested member is one existing
pair route, including the route to original root. No
eligibility edge/face test is used by this NUMERIC read. -/
theorem axialFallbackReads(root:Site n)(u i:Label)(o:FrameOrder):
    (actualRouteReads (rawSite L J root u)
      (rawPairPath L J u i o)).toFinset⊆rawGoodSiteReads L J root:=by
  rw [rawGoodSiteEq]
  intro l hl
  exact actualAllOrderPairLinkMem root lift u i o l (List.mem_toFinset.mp hl)

end LiteralRaw
end
end U07ActualGoodBondMIDCore
#print axioms U07ActualGoodBondMIDCore.actualAllOrderPairLinkMem
#print axioms U07ActualGoodBondMIDCore.rawRootSiteEq
#print axioms U07ActualGoodBondMIDCore.rawGoodSiteEq
#print axioms U07ActualGoodBondMIDCore.rawGoodBondEq
#print axioms U07ActualGoodBondMIDCore.axialFallbackReads
