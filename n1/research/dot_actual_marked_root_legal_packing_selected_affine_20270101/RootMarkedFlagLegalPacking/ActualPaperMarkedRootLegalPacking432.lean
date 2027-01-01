import ActualPaperMarkedRootComponentRegroup432

/-! Original finite legal selected packing for the marked-root
correction. Each old exceptional assigned flag is retained exactly
once; regular missing terms carry no assigned flags themselves.
The legal packing conditions are literal finite predicates (not
meanings changed by new support or a physical density). -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators
variable {X V:Type*}[DecidableEq X][DecidableEq V]
noncomputable section

structure ActualPaperMarkedLegalPacking432 (X V:Type*) [DecidableEq X] [DecidableEq V] where
  flags:Finset X
  vertices:Finset V
  exceptional:Finset V
  oldSupport:V→Finset X
  enlargedSupport:V→Finset X
  assigned:V→Finset X
  exceptional_subset:exceptional⊆vertices
  grow:∀v∈vertices,oldSupport v⊆enlargedSupport v
  assigned_old:∀v∈vertices,assigned v⊆oldSupport v
  assigned_flag:∀v∈vertices,assigned v⊆flags
  assigned_partition:vertices.biUnion assigned=flags
  assigned_disjoint:∀v∈vertices,∀w∈vertices,v≠w→Disjoint (assigned v) (assigned w)
  regular_empty:∀v∈vertices,v∉exceptional→assigned v=∅
  exceptional_nonempty:∀v∈exceptional,(assigned v).Nonempty
  exceptional_old_disjoint:∀v∈exceptional,∀w∈exceptional,v≠w→Disjoint (oldSupport v) (oldSupport w)
  missing_guard:∀v∈vertices,v∉exceptional→
    Disjoint (oldSupport v) flags ∧ ¬Disjoint (enlargedSupport v\oldSupport v) flags

variable (P:ActualPaperMarkedLegalPacking432 X V)

theorem actualPaperLegalPackingEveryFlagOwner432(x:X)(hx:x∈P.flags):
    ∃v∈P.vertices,x∈P.assigned v:=by
  rw [←P.assigned_partition] at hx
  exact Finset.mem_biUnion.mp hx

theorem actualPaperLegalPackingComponentFlags432(root:V):
    let C:=actualPaperMarkedComponent432 P.vertices P.enlargedSupport root
    (C.biUnion P.enlargedSupport)∩P.flags=C.biUnion P.assigned:=by
  exact actualPaperMarkedComponentFlagEquality432 P.flags P.vertices P.oldSupport
    P.enlargedSupport P.assigned root P.grow
    (fun v hv=>⟨P.assigned_old v hv,P.assigned_flag v hv⟩)
    (actualPaperLegalPackingEveryFlagOwner432 P)

theorem actualPaperLegalPackingMissingOwner432(root v:V)
    (hv:v∈actualPaperMarkedComponent432 P.vertices P.enlargedSupport root)
    (hreg:v∉P.exceptional):
    ∃w∈actualPaperMarkedComponent432 P.vertices P.enlargedSupport root,
      w∈P.exceptional ∧ w≠v ∧ ∃x∈P.assigned w,x∈P.enlargedSupport v ∧ x∉P.oldSupport v:=by
  classical
  let C:=actualPaperMarkedComponent432 P.vertices P.enlargedSupport root
  have hC:C⊆P.vertices:=by
    unfold C actualPaperMarkedComponent432
    exact Finset.filter_subset _ _
  obtain ⟨w,hw,hne,x,hx,he,ho⟩:=
    actualPaperMissingRegularHasSameComponentOwner432 P.flags P.vertices C
      P.oldSupport P.enlargedSupport P.assigned hC P.grow
      (fun w hw=>⟨P.assigned_old w hw,P.assigned_flag w hw⟩)
      (actualPaperLegalPackingEveryFlagOwner432 P)
      (actualPaperMarkedComponentClosed432 P.vertices P.enlargedSupport root)
      v hv (P.missing_guard v (hC hv) hreg).2
  have hwexc:w∈P.exceptional:=by
    by_contra hn
    rw [P.regular_empty w (hC hw) hn] at hx
    exact Finset.notMem_empty x hx
  exact ⟨w,hw,hwexc,hne,x,hx,he,ho⟩

theorem actualPaperLegalPackingComponentNonemptyFlags432(root:V)
    (hroot:root∈P.vertices):
    ((actualPaperMarkedComponent432 P.vertices P.enlargedSupport root).biUnion P.assigned).Nonempty:=by
  classical
  have hr:root∈actualPaperMarkedComponent432 P.vertices P.enlargedSupport root:=by
    simp only [actualPaperMarkedComponent432,Finset.mem_filter]
    exact ⟨hroot,Relation.EqvGen.refl _⟩
  by_cases he:root∈P.exceptional
  · obtain ⟨x,hx⟩:=P.exceptional_nonempty root he
    exact ⟨x,Finset.mem_biUnion.mpr ⟨root,hr,hx⟩⟩
  · obtain ⟨w,hw,hexc,hne,x,hx,hxe,hxo⟩:=actualPaperLegalPackingMissingOwner432 P root root hr he
    exact ⟨x,Finset.mem_biUnion.mpr ⟨w,hw,hx⟩⟩

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPaperLegalPackingEveryFlagOwner432
#print axioms Step17Source.Occupied.Marked.actualPaperLegalPackingComponentFlags432
#print axioms Step17Source.Occupied.Marked.actualPaperLegalPackingMissingOwner432
#print axioms Step17Source.Occupied.Marked.actualPaperLegalPackingComponentNonemptyFlags432
