import ActualPaperMarkedRootActualComponents432

/-! Exact component regrouping for the original selected even factors.
Components are quotients of the actual enlarged-overlap relation, not
a chosen owner. Original support guard tests can be evaluated against
the exact component assigned-set union, and the exterior remains good.
Odd signed product ordering and analytic weights are separate. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators
variable {X V:Type*}[DecidableEq X][DecidableEq V]
noncomputable section

def actualPaperMarkedComponentKey432(all:Finset V)(enlarged:V→Finset X)(v:V):
    Quotient (Relation.EqvGen.setoid (actualPaperMarkedOverlap432 all enlarged)):=
  Quotient.mk _ v

theorem actualPaperMarkedComponentKeyEq432(all:Finset V)(enlarged:V→Finset X)(v w:V):
    actualPaperMarkedComponentKey432 all enlarged v=actualPaperMarkedComponentKey432 all enlarged w ↔
      Relation.EqvGen (actualPaperMarkedOverlap432 all enlarged) v w:=by
  constructor
  · exact Quotient.exact
  · intro h
    exact Quotient.sound (s:=Relation.EqvGen.setoid (actualPaperMarkedOverlap432 all enlarged)) h

theorem actualPaperMarkedComponentEvenProduct432 {R:Type*}[CommMonoid R]
    (all:Finset V)(enlarged:V→Finset X)(weight:V→R):
    (∏ v∈all,weight v)=
      (by classical
          exact ∏ key∈all.image (actualPaperMarkedComponentKey432 all enlarged),
            ∏ v∈all.filter (fun v=>actualPaperMarkedComponentKey432 all enlarged v=key),weight v):=by
  classical
  symm
  exact Finset.prod_fiberwise_of_maps_to (fun v hv=>Finset.mem_image.mpr ⟨v,hv,rfl⟩) _

theorem actualPaperMarkedComponentGuardRead432
    (D:Finset X)(all:Finset V)(old enlarged assigned:V→Finset X)(root v:V)
    (hGrow:∀v∈all,old v⊆enlarged v)
    (hAssigned:∀v∈all,assigned v⊆old v ∧ assigned v⊆D)
    (hOwner:∀x∈D,∃w∈all,x∈assigned w)
    (hv:v∈actualPaperMarkedComponent432 all enlarged root)
    (S:Finset X)(hS:S⊆enlarged v):
    let C:=actualPaperMarkedComponent432 all enlarged root
    let J:=C.biUnion assigned
    Disjoint S D ↔ Disjoint S J:=by
  classical
  intro C J
  have he: (C.biUnion enlarged)∩D=J:=
    actualPaperMarkedComponentFlagEquality432 D all old enlarged assigned root hGrow hAssigned hOwner
  have hs:S⊆C.biUnion enlarged:=by
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨v,hv,hS hx⟩
  rw [←he]
  simp only [Finset.disjoint_left,Finset.mem_inter]
  constructor
  · intro h x hx hxd
    exact h hx hxd.2
  · intro h x hx hd
    exact h hx ⟨hs hx,hd⟩

theorem actualPaperMarkedComponentExteriorGood432
    (D:Finset X)(all:Finset V)(old enlarged assigned:V→Finset X)(root:V)
    (hGrow:∀v∈all,old v⊆enlarged v)
    (hAssigned:∀v∈all,assigned v⊆old v ∧ assigned v⊆D)
    (hOwner:∀x∈D,∃w∈all,x∈assigned w):
    let C:=actualPaperMarkedComponent432 all enlarged root
    Disjoint ((C.biUnion enlarged)\(C.biUnion assigned)) D:=by
  classical
  intro C
  have he:(C.biUnion enlarged)∩D=C.biUnion assigned:=
    actualPaperMarkedComponentFlagEquality432 D all old enlarged assigned root hGrow hAssigned hOwner
  rw [Finset.disjoint_left]
  intro x hx hd
  obtain ⟨hxU,hxJ⟩:=Finset.mem_sdiff.mp hx
  exact hxJ (he ▸ Finset.mem_inter.mpr ⟨hxU,hd⟩)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPaperMarkedComponentKeyEq432
#print axioms Step17Source.Occupied.Marked.actualPaperMarkedComponentEvenProduct432
#print axioms Step17Source.Occupied.Marked.actualPaperMarkedComponentGuardRead432
#print axioms Step17Source.Occupied.Marked.actualPaperMarkedComponentExteriorGood432
