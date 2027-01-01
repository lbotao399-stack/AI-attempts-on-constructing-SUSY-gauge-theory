import ActualChronologicalProjectedSupport432
import OriginalActualOrdinaryProjectedComponentWindow851

/-! Exact GEOMETRY-ONLY old ordinary → author projected support
adapter. Actual original ordinary fine support is native N-grid,
not author compound hard2 fine grid. Mid-site embedding followed
by existing compound_parent_at_mid gives the genuine original
ordinary parent. Keep original ordinary decorated record and all
its numerical read/path roles separately; do not claim the packed
base field is a full numerical hard2 record. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualOrdinaryProjectedComponentWindow851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

/-- Literal original support only, encoded at its actual MID
site. No synthetic half-link path or duplicate hard2 coordinate
read. Original D remains authoritative for query classes. -/
def actualOldOrdinaryProjectedGraphAdapter432
    (cutN:Paper.Lattice N)(D:ActualOrdinaryDecoratedRead N.val M.val):
    ActualOutputDecoratedRead N M where
  fine:=
    { base:=(ordinaryFineCompleteSupport D).image (fun x=>Paper.fineSite (siteEquiv N cutN x))
      finePaths:=[]
      midReads:=[]
      slots:=[]
      comparisonDeletedSlots:=[]
      positiveTests:=∅
      negativeTests:=∅
      priorityReads:=∅
      repairReads:=∅
      tagLawReads:=∅
      windowReads:=∅
      frozenReads:=∅ }
  output:=D.outputSupport

theorem actualOldOrdinaryProjectedGraphAdapter_support432
    (L:ℕ)(cutN:Paper.Lattice N)(D:ActualOrdinaryDecoratedRead N.val M.val):
    projectedDecoratedSupport N M L cutN (actualOldOrdinaryProjectedGraphAdapter432 cutN D)=
      ordinaryOutputCompleteSupport L D:=by
  classical
  unfold actualOldOrdinaryProjectedGraphAdapter432 projectedDecoratedSupport
    decoratedSupport ordinaryOutputCompleteSupport
  simp only [List.map_nil,List.foldr_nil,List.toFinset_nil,Finset.union_empty]
  rw [Finset.image_image]
  congr 1
  apply Finset.image_congr
  intro x hx
  simp [Function.comp_def,compound_parent_at_mid]

/-- Exact same physical projected graph, hence original actual
connected components, B/K/E key grouping and used ownership
can use the adapter only at this geometry interface. -/
theorem actualOldOrdinaryProjectedGraphAdapter_graph432 {V:Type}
    (L:ℕ)(cutN:Paper.Lattice N)(D:V→ActualOrdinaryDecoratedRead N.val M.val):
    actualProjectedDecoratedComponents N M L cutN
      (fun v=>actualOldOrdinaryProjectedGraphAdapter432 cutN (D v))=
      actualOrdinaryProjectedComponents D L:=by
  unfold actualProjectedDecoratedComponents actualOrdinaryProjectedComponents
  congr 1
  funext v
  exact actualOldOrdinaryProjectedGraphAdapter_support432 L cutN (D v)

end
end Step17Source.Occupied.Marked
