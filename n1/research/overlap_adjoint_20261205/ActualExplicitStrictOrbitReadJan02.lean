import Mathlib.Data.Finset.Union
import Mathlib.Data.List.Basic
import Mathlib.Data.Finset.Image

namespace ActualExplicitStrictOrbitReadJan02
variable {FL CL FS CS I : Type} [DecidableEq FL] [DecidableEq CL]
  [DecidableEq FS] [DecidableEq CS] [DecidableEq I] [Fintype I]

inductive PhysicalRead (FL CL FS CS : Type) where
  | raw (e:FL)
  | column (e:FL)
  | incoming (e:FL)
  | coarse (e:CL)
  | fineSite (x:FS)
  | coarseSite (x:CS)

local notation "Read" => PhysicalRead FL CL FS CS

def rawRead : Read → Option FL
  | .raw e => some e
  | _ => none
def columnRead : Read → Option FL
  | .column e => some e
  | _ => none
def incomingRead : Read → Option FL
  | .incoming e => some e
  | _ => none
def coarseRead : Read → Option CL
  | .coarse e => some e
  | _ => none
def fineSiteRead : Read → Option FS
  | .fineSite x => some x
  | _ => none
def coarseSiteRead : Read → Option CS
  | .coarseSite x => some x
  | _ => none

def getSet {T : Type} [DecidableEq T] (f:Read→Option T) (r:List Read):Finset T :=
  (r.filterMap f).toFinset

theorem getSet_append {T : Type} [DecidableEq T] (f:Read→Option T) (r s:List Read):
    getSet f (r++s) = getSet f r ∪ getSet f s := by
  simp [getSet, List.filterMap_append, List.toFinset_append]

-- Literal old source: independent column and incoming closure maps.
variable (columnRaw incomingRaw:FL→Finset FL)
variable (heldCoarse:CL→Finset CL) (columnCoarse:FL→Finset CL)

def fullRawSet (r:List Read) (guardRaw:Finset FL):Finset FL :=
   (getSet rawRead r ∪ guardRaw) ∪ ((getSet columnRead r).biUnion columnRaw) ∪
     ((getSet incomingRead r).biUnion incomingRaw)

def fullCoarseSet (r:List Read) (guardCoarse:Finset CL):Finset CL :=
    guardCoarse ∪ ((getSet coarseRead r).biUnion heldCoarse) ∪
      ((getSet columnRead r).biUnion columnCoarse)

theorem biUnionInputUnion {A B:Type} [DecidableEq A] [DecidableEq B]
    (s t:Finset A)(f:A→Finset B):
    (s∪t).biUnion f=s.biUnion f∪t.biUnion f:=by
  ext x
  simp only [Finset.mem_biUnion,Finset.mem_union]
  constructor
  · rintro ⟨i,h,hx⟩
    rcases h with h|h
    · exact Or.inl ⟨i,h,hx⟩
    · exact Or.inr ⟨i,h,hx⟩
  · intro h
    rcases h with ⟨i,h,hx⟩|⟨i,h,hx⟩
    · exact ⟨i,Or.inl h,hx⟩
    · exact ⟨i,Or.inr h,hx⟩

theorem fullRawAppend(r s:List Read)(gr gs:Finset FL):
    fullRawSet columnRaw incomingRaw (r++s) (gr∪gs)=
      fullRawSet columnRaw incomingRaw r gr ∪ fullRawSet columnRaw incomingRaw s gs:=by
  simp only [fullRawSet,getSet_append,biUnionInputUnion]
  ac_rfl

theorem fullCoarseAppend(r s:List Read)(gr gs:Finset CL):
    fullCoarseSet heldCoarse columnCoarse (r++s) (gr∪gs)=
      fullCoarseSet heldCoarse columnCoarse r gr ∪ fullCoarseSet heldCoarse columnCoarse s gs:=by
  simp only [fullCoarseSet,getSet_append,biUnionInputUnion]
  ac_rfl

def usedCoordinates (loc:I→FL×Fin 3)(S:Finset FL):Finset I :=
  Finset.univ.filter (fun i=>(loc i).1∈S)
theorem usedUnion(loc:I→FL×Fin 3)(S T:Finset FL):
    usedCoordinates loc (S∪T)=usedCoordinates loc S∪usedCoordinates loc T:=by
  ext i
  simp [usedCoordinates]
theorem explicitUsedIncluded(loc:I→FL×Fin 3)(Z:Finset I)(S:Finset FL):
    Z⊆usedCoordinates loc (S∪Z.image (fun i=>(loc i).1)):=by
  intro i hi
  simp only [usedCoordinates,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
  exact Or.inr (Finset.mem_image.mpr ⟨i,hi,rfl⟩)

end ActualExplicitStrictOrbitReadJan02
#print axioms ActualExplicitStrictOrbitReadJan02.getSet_append
#print axioms ActualExplicitStrictOrbitReadJan02.fullRawAppend
#print axioms ActualExplicitStrictOrbitReadJan02.fullCoarseAppend
#print axioms ActualExplicitStrictOrbitReadJan02.usedUnion
#print axioms ActualExplicitStrictOrbitReadJan02.explicitUsedIncluded
