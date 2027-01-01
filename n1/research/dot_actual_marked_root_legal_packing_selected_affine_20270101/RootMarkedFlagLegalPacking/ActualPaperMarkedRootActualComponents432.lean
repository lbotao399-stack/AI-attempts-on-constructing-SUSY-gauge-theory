import ActualPaperMarkedRootFlagComponent432
import Mathlib.Logic.Relation

/-! Construct the actual finite marked packing graph from selected
vertices and their enlarged physical supports. Its components are
equivalence classes of the genuine overlap relation. Original masks,
assigned flags and vertices are never replaced by enlarged supports. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators
variable {X V:Type*}[DecidableEq X][DecidableEq V]
noncomputable section

def actualPaperMarkedOverlap432(all:Finset V)(enlarged:V→Finset X)(v w:V):Prop:=
  v∈all ∧ w∈all ∧ (enlarged v∩enlarged w).Nonempty

def actualPaperMarkedComponent432(all:Finset V)(enlarged:V→Finset X)(root:V):Finset V:=by
  classical
  exact all.filter (fun v=>Relation.EqvGen (actualPaperMarkedOverlap432 all enlarged) root v)

theorem actualPaperMarkedComponentClosed432(all:Finset V)(enlarged:V→Finset X)(root:V)
    (v:V)(hv:v∈actualPaperMarkedComponent432 all enlarged root)
    (w:V)(hw:w∈all)(h:(enlarged v∩enlarged w).Nonempty):
    w∈actualPaperMarkedComponent432 all enlarged root:=by
  classical
  simp only [actualPaperMarkedComponent432,Finset.mem_filter] at hv ⊢
  exact ⟨hw,Relation.EqvGen.trans _ _ _ hv.2
    (Relation.EqvGen.rel _ _ ⟨hv.1,hw,h⟩)⟩

theorem actualPaperMarkedComponentFlagEquality432
    (D:Finset X)(all:Finset V)(old enlarged assigned:V→Finset X)(root:V)
    (hGrow:∀v∈all,old v⊆enlarged v)
    (hAssigned:∀v∈all,assigned v⊆old v ∧ assigned v⊆D)
    (hOwner:∀x∈D,∃v∈all,x∈assigned v):
    ((actualPaperMarkedComponent432 all enlarged root).biUnion enlarged)∩D=
      (actualPaperMarkedComponent432 all enlarged root).biUnion assigned:=by
  classical
  have hC:actualPaperMarkedComponent432 all enlarged root⊆all:=by
    unfold actualPaperMarkedComponent432
    exact Finset.filter_subset _ _
  exact actualPaperFlagComponentAssigned432 D all _ old enlarged assigned
    hC hGrow hAssigned hOwner (actualPaperMarkedComponentClosed432 all enlarged root)

theorem actualPaperDistinctMarkedComponentsDisjoint432
    (all:Finset V)(enlarged:V→Finset X)(r s:V)
    (hrs:¬Relation.EqvGen (actualPaperMarkedOverlap432 all enlarged) r s):
    Disjoint ((actualPaperMarkedComponent432 all enlarged r).biUnion enlarged)
      ((actualPaperMarkedComponent432 all enlarged s).biUnion enlarged):=by
  classical
  rw [Finset.disjoint_left]
  intro x hxr hxs
  obtain ⟨v,hv,hxv⟩:=Finset.mem_biUnion.mp hxr
  obtain ⟨w,hw,hxw⟩:=Finset.mem_biUnion.mp hxs
  simp only [actualPaperMarkedComponent432,Finset.mem_filter] at hv hw
  have hvw:Relation.EqvGen (actualPaperMarkedOverlap432 all enlarged) v w:=
    Relation.EqvGen.rel _ _ ⟨hv.1,hw.1,⟨x,Finset.mem_inter.mpr ⟨hxv,hxw⟩⟩⟩
  exact hrs (Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.trans _ _ _ hv.2 hvw) (Relation.EqvGen.symm _ _ hw.2))

theorem actualPaperOriginalFlagOwnerUnique432
    (all:Finset V)(assigned:V→Finset X)(hdis:∀v∈all,∀w∈all,v≠w→
      Disjoint (assigned v) (assigned w))
    (v w:V)(hv:v∈all)(hw:w∈all)(x:X)(hx:x∈assigned v)(hy:x∈assigned w):v=w:=by
  by_contra hn
  exact (Finset.disjoint_left.mp (hdis v hv w hw hn)) hx hy

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPaperMarkedComponentClosed432
#print axioms Step17Source.Occupied.Marked.actualPaperMarkedComponentFlagEquality432
#print axioms Step17Source.Occupied.Marked.actualPaperDistinctMarkedComponentsDisjoint432
#print axioms Step17Source.Occupied.Marked.actualPaperOriginalFlagOwnerUnique432
