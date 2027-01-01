import B7ActualOldOccupiedProtectedPostHAverage432
import B7ActualOldOccupiedPostOriginalKeyRegister432

/-! Complete actual transformed protected post registration
ORBIT: one original symmetric remoteness decision, whole
finite transformed support union before graph, same actual
physical source. Each channel's numerical pullback and
physical read transport must come from actual signed path
registry, not an arbitrary set. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 ActualFiniteSU2OverlapU01
  ActualGeneratedSeedGeometry851 ActualOrdinaryProjectedComponentWindow851
noncomputable section
variable {N M:ℕ+}{Key Seed:Type}[Fintype Seed]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "H"=>ActualStationaryHChannel

/-- Numeric geometry for each actual pulled channel and its
corresponding COMPLETE physical transformed original read.
True signed path correspondence incl all guard/argument
reads, common rooted rectangle and length receipt required. -/
structure ActualOldOccupiedPostOrbitRegister432 (N M:ℕ+)(Key:Type) where
  numeric:H→Key→ActualOldOccupiedPostPhysicalGeometry432 N M
  physicalRead:H→Key→ActualOrdinaryDecoratedRead N.val M.val
  sameShort:∀h h' k,((numeric h k).len≤(numeric h k).cut)↔
    ((numeric h' k).len≤(numeric h' k).cut)

variable (Q:ActualOldOccupiedPostOrbitRegister432 N M Key)

def actualOldOccupiedPostOrbitRemote432(k:Key):Bool:=
  decide (∀h:H,(Q.numeric h k).remote=true)

/-- Every channel short formula sees the SAME symmetric
decision. Each retains its literal own argument/hard/hull
numeric values and all physical reads. -/
def actualOldOccupiedPostOrbitNumeric432(h:H)(k:Key):
    ActualOldOccupiedPostPhysicalGeometry432 N M:=
  {Q.numeric h k with remote:=actualOldOccupiedPostOrbitRemote432 Q k}

theorem actualOldOccupiedPostOrbitRemoteAll432(k:Key)
    (hs:actualOldOccupiedPostOrbitRemote432 Q k=true)(h:H):
    (Q.numeric h k).remote=true:=
  (of_decide_eq_true hs) h

theorem actualOldOccupiedPostOrbitRemoteFail432(k:Key)
    (hf:actualOldOccupiedPostOrbitRemote432 Q k=false):
    ∃h:H,(Q.numeric h k).remote=false:=by
  classical
  by_contra hn
  have h:∀h:H,(Q.numeric h k).remote=true:=by
    intro h
    cases he:(Q.numeric h k).remote
    · exact (hn ⟨h,he⟩).elim
    · rfl
  exact Bool.false_ne_true (hf.symm.trans (decide_eq_true h))

def actualOldOccupiedPostOrbitEmpty432:ActualOrdinaryDecoratedRead N.val M.val:=
  ⟨∅,[],∅,∅,∅,∅,∅,∅,∅,∅,∅,∅⟩

/-- Whole fixed geometric H union. This only adds actual
dependency fields; does not multiply numeric coefficient,
create another factor or identify old incomplete graph. -/
def actualOldOccupiedPostOrbitPhysicalRead432(k:Key):ActualOrdinaryDecoratedRead N.val M.val:=
  ((Finset.univ:Finset H).toList.map (fun h=>Q.physicalRead h k)).foldr
    actualOldOccupiedPostDecoratedUnion432 actualOldOccupiedPostOrbitEmpty432

variable (L:ℕ)

theorem actualOldOccupiedPostOrbitUnionSupport432
    (a b:ActualOrdinaryDecoratedRead N.val M.val):
    ordinaryOutputCompleteSupport L (actualOldOccupiedPostDecoratedUnion432 a b)=
      ordinaryOutputCompleteSupport L a∪ordinaryOutputCompleteSupport L b:=by
  simp [actualOldOccupiedPostDecoratedUnion432,ordinaryOutputCompleteSupport,
    ordinaryFineCompleteSupport,List.map_append,List.foldr_append,
    Finset.image_union,Finset.union_assoc,Finset.union_left_comm,Finset.union_comm]

theorem actualOldOccupiedPostOrbitReadSubset432(k:Key)(h:H):
    ordinaryOutputCompleteSupport L (Q.physicalRead h k)⊆
      ordinaryOutputCompleteSupport L (actualOldOccupiedPostOrbitPhysicalRead432 Q k):=by
  unfold actualOldOccupiedPostOrbitPhysicalRead432
  have hh:Q.physicalRead h k∈(Finset.univ:Finset H).toList.map
      (fun h=>Q.physicalRead h k):=List.mem_map.mpr ⟨h,by simp,rfl⟩
  generalize (Finset.univ:Finset H).toList.map (fun h=>Q.physicalRead h k)=ls at hh ⊢
  induction ls with
  | nil=>simp at hh
  | cons a ls ih=>
    rw [List.foldr_cons,actualOldOccupiedPostOrbitUnionSupport432]
    rcases List.mem_cons.mp hh with he|hm
    · rw [←he];exact Finset.subset_union_left
    · exact (ih hm).trans Finset.subset_union_right

variable (sites:Seed→Finset (NativeSite M.val))
/-- Exact true failed remote witness in one actual transformed
channel. It must be the actual original deciding physical
seed in that channel's complete physical read (not numeric
pulled-site without physical reindex). -/
variable (hfail:∀h k,(Q.numeric h k).len≤(Q.numeric h k).cut→
    (Q.numeric h k).remote=false→
      ∃s:Seed,∃y∈sites s,y∈ordinaryOutputCompleteSupport L (Q.physicalRead h k))

theorem actualOldOccupiedPostOrbitFailureWitness432(k:Key)(h:H)
    (hshort:(Q.numeric h k).len≤(Q.numeric h k).cut)
    (hf:actualOldOccupiedPostOrbitRemote432 Q k=false):
    ∃s:Seed,∃y∈sites s,y∈ordinaryOutputCompleteSupport L
      (actualOldOccupiedPostOrbitPhysicalRead432 Q k):=by
  obtain ⟨h',hh⟩:=actualOldOccupiedPostOrbitRemoteFail432 Q k hf
  obtain ⟨s,y,hy,hread⟩:=hfail h' k ((Q.sameShort h h' k).1 hshort) hh
  exact ⟨s,y,hy,actualOldOccupiedPostOrbitReadSubset432 Q L k h' hread⟩

end
end Step17Source.Occupied.Marked
