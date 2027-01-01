import ActualPaperMarkedRootLegalPacking432

/-! Exact recording and inverse splitting of the component packing.
Vertices are original factor occurrence labels, not physical sites or
old supports. Thus distinct vertices at coincident supports survive
the quotient regrouping and are recovered exactly once. The final
weight identity concerns commuting combined-even factors. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators
variable {X V:Type*}[DecidableEq X][DecidableEq V]
noncomputable section

def actualPaperRecordedComponent432
    (all:Finset V)(enlarged:V→Finset X)
    (key:Quotient (Relation.EqvGen.setoid (actualPaperMarkedOverlap432 all enlarged))):Finset V:=by
  classical
  exact all.filter (fun v=>actualPaperMarkedComponentKey432 all enlarged v=key)

def actualPaperRecordedComponents432
    (all:Finset V)(enlarged:V→Finset X):Finset (Finset V):=by
  classical
  exact (all.image (actualPaperMarkedComponentKey432 all enlarged)).image
    (actualPaperRecordedComponent432 all enlarged)

theorem actualPaperRecordedComponentsRecover432
    (all:Finset V)(enlarged:V→Finset X):
    (actualPaperRecordedComponents432 all enlarged).biUnion id=all:=by
  classical
  ext v
  constructor
  · intro hv
    obtain ⟨C,hC,hvC⟩:=Finset.mem_biUnion.mp hv
    obtain ⟨key,hkey,hEq⟩:=Finset.mem_image.mp hC
    subst C
    exact (Finset.mem_filter.mp hvC).1
  · intro hv
    let key:=actualPaperMarkedComponentKey432 all enlarged v
    let C:=actualPaperRecordedComponent432 all enlarged key
    refine Finset.mem_biUnion.mpr ⟨C,?_,?_⟩
    · exact Finset.mem_image.mpr ⟨key,Finset.mem_image.mpr ⟨v,hv,rfl⟩,rfl⟩
    · exact Finset.mem_filter.mpr ⟨hv,rfl⟩

theorem actualPaperRecordedComponentsPairwise432
    (all:Finset V)(enlarged:V→Finset X):
    Set.PairwiseDisjoint (↑(actualPaperRecordedComponents432 all enlarged):Set (Finset V)) id:=by
  classical
  intro C hC D hD hne
  obtain ⟨c,hc,rfl⟩:=Finset.mem_image.mp hC
  obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hD
  change Disjoint (actualPaperRecordedComponent432 all enlarged c) (actualPaperRecordedComponent432 all enlarged d)
  rw [Finset.disjoint_left]
  intro v hv hw
  have he:actualPaperMarkedComponentKey432 all enlarged v=c:=(Finset.mem_filter.mp hv).2
  have hf:actualPaperMarkedComponentKey432 all enlarged v=d:=(Finset.mem_filter.mp hw).2
  exact hne (congrArg (actualPaperRecordedComponent432 all enlarged) (he.symm.trans hf))

theorem actualPaperRecordedComponentsEvenWeight432 {R:Type*}[CommMonoid R]
    (all:Finset V)(enlarged:V→Finset X)(weight:V→R):
    (∏ v∈all,weight v)=
      ∏ C∈actualPaperRecordedComponents432 all enlarged,∏ v∈C,weight v:=by
  classical
  calc
    ∏ v∈all,weight v = ∏ v∈(actualPaperRecordedComponents432 all enlarged).biUnion id,weight v := by
      rw [actualPaperRecordedComponentsRecover432]
    _ = _ := Finset.prod_biUnion (f:=weight) (actualPaperRecordedComponentsPairwise432 all enlarged)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPaperRecordedComponentsRecover432
#print axioms Step17Source.Occupied.Marked.actualPaperRecordedComponentsPairwise432
#print axioms Step17Source.Occupied.Marked.actualPaperRecordedComponentsEvenWeight432
