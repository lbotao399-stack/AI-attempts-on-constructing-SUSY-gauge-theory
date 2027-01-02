import B7ActualOldOccupiedPostGeometricReadRegister432
import ActualCProtectedOuterHeldJan02
import ActualStationaryCenteredIncidenceCandidateJan02

/-! Actual fresh protected numeric hull from DIRECT geometric
kernel reads, not preexpanded repair or negative-test closure.
All original old structural raw tokens retained separately.
Source-only: exact label direct-read/length and common rectangle
receipt must be bound on the literal corrected master. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Step17Source.Occupied.ExplicitRawC234Jan02
open XuGap.ActualStationarySignedAxialIncidence432
open XuGap XuGap.Sprint19 ActualFiniteSU2OverlapU01
 ActualNativeSignedRootedPredictor851 ActualReplicaParent851 ActualReplicaPlaquette851
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩
local notation "Read" => ActualOldPhysicalRead432 N.val M.val

/-- Numeric direct tokens must be emitted from the same literal
graph/SLog constructors using direct geometric read maps,
BEFORE clipping/repair/assignment read-set enlargement. -/
def actualCorrectedPostDirectFineJan02(tokens:List Read):Finset (Link N.val):=
  ActualOldPhysicalRead432.rawSet tokens∪
  ActualOldPhysicalRead432.columnSet tokens∪
  ActualOldPhysicalRead432.incomingSet tokens

def actualCorrectedPostDirectCoarseJan02(L:ℕ)(tokens:List Read):Finset (Link M.val):=
  ActualOldPhysicalRead432.coarseSet tokens∪
  actualCOuterCoarseFromFine (M:=M) L (actualCorrectedPostDirectFineJan02 tokens)

/-- Same actual common short rectangle root and centered axial
route as the current C worker. This fresh minimal argument set
must be declared before physical fit; an already fixed larger
original numeric argument list is not shrunk. -/
def actualCorrectedPostFreshHullJan02
    (L:ℕ)(root:Site M.val)(tokens:List Read):ActualOldOccupiedShortAxialHull432 N M where
  anchor:=root
  route:=centeredAxisRoute root
  fine:=actualCorrectedPostDirectFineJan02 tokens
  coarse:=actualCorrectedPostDirectCoarseJan02 L tokens

def actualCorrectedPostExtraAxialSitesJan02
    (L:ℕ)(h:ActualOldOccupiedShortAxialHull432 N M)
    (exterior:Finset (Site M.val)):Finset (Site M.val):=
  actualOldPhysicalLinkEndpoints432 h.coarse∪
    h.fine.image (fun e=>physicalParent (m:=M.val) L e.1)∪exterior

def actualCorrectedPostExtraHeldJan02
    (L:ℕ)(h:ActualOldOccupiedShortAxialHull432 N M)
    (exterior:Finset (Site M.val)):Finset (Link M.val):=
  h.coarse∪actualCOuterCoarseFromFine (M:=M) L h.fine∪
    (actualCorrectedPostExtraAxialSitesJan02 L h exterior).biUnion
      (fun x=>(actualRouteReads h.anchor (h.route x)).toFinset)

/-- The maximum, not sum, of the declared exact rooted route lengths.
With endpoint-valid connected numeric path labels this is bounded by the
original lifted path length after the genuine fine/coarse conversion. -/
def actualCorrectedPostMaxRootLengthJan02
    (L:ℕ)(h:ActualOldOccupiedShortAxialHull432 N M)
    (exterior:Finset (Site M.val)):ℕ :=
  (actualCorrectedPostExtraAxialSitesJan02 L h exterior).sup
    (fun x=>(h.route x).length)

def actualCorrectedPostEnlargedLengthJan02
    (L D:ℕ)(h:ActualOldOccupiedShortAxialHull432 N M)
    (exterior:Finset (Site M.val)):ℕ :=
  D + L * actualCorrectedPostMaxRootLengthJan02 L h exterior

/-- Actual extra geometric tokens registered BEFORE selection,
including original inverse frame at each graph exterior site.
These are NOT the raw hard-argument list. Preserve the old
original raw/repair/decision tokens separately for all branches. -/
def actualCorrectedPostProtectedReadsJan02
    (L:ℕ)(h:ActualOldOccupiedShortAxialHull432 N M)
    (exterior:Finset (Site M.val)):List Read:=
  h.fine.toList.map ActualOldPhysicalRead432.raw++
    (actualCorrectedPostExtraHeldJan02 L h exterior).toList.map ActualOldPhysicalRead432.coarse++
    exterior.toList.map ActualOldPhysicalRead432.coarseSite

theorem actualCorrectedPostFineArgsReadJan02
    (L:ℕ)(h:ActualOldOccupiedShortAxialHull432 N M)
    (exterior:Finset (Site M.val))(e:Link N.val)(he:e∈h.fine):
    ActualOldPhysicalRead432.raw e∈actualCorrectedPostProtectedReadsJan02 L h exterior:=by
  unfold actualCorrectedPostProtectedReadsJan02
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨e,by simpa using he,rfl⟩))

/-- Whole geometric numbered argument list of this fresh hull,
one χout per distinct physical coarse/fine vector. Actual
endpoint frame/axial path links only affect the held read
closure unless they are themselves numeric b arguments. -/
def actualCorrectedPostFreshArgsJan02
    (h:ActualOldOccupiedShortAxialHull432 N M):List (ActualOldOccupiedOuterArgument432 N M):=
  actualCFreshOuterArguments h

end
end Step17Source.Occupied.Marked
