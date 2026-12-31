import ActualChronologicalJoinedSupport432
import ActualChronologicalSelectedWindowSupport432

/-! Original (11.1) joined support lives in OUTPUT sites, not raw FINE
sites. Actual first compound cell projection passes through hard-mid
then ordinary centered parent. Retain literal output-only query sites
such as mandatory geometry/owner roots, with all physical fine path
reads and deleted comparison slots projected. Source only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators
variable (N M:ℕ+) (L:ℕ) (cutN:Paper.Lattice N)

structure ActualOutputDecoratedRead (N M:ℕ+) where
  fine:ActualDecoratedRead N
  output:Finset (NativeSite M.val)

def projectedDecoratedSupport (D:ActualOutputDecoratedRead N M):Finset (NativeSite M.val):=
  (decoratedSupport N D.fine).image (compoundNativeParent N M L cutN)∪D.output

theorem actualProjectedFineReadMem (D:ActualOutputDecoratedRead N M)(x:FSite N)
    (hx:x∈decoratedSupport N D.fine):
    compoundNativeParent N M L cutN x∈projectedDecoratedSupport N M L cutN D:=by
  classical
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩)

theorem actualProjectedOutputReadMem (D:ActualOutputDecoratedRead N M)(x:NativeSite M.val)
    (hx:x∈D.output):x∈projectedDecoratedSupport N M L cutN D:=
  Finset.mem_union_right _ hx

variable {V:Type*}(D:V→ActualOutputDecoratedRead N M)

def actualProjectedDecoratedComponents :=
  XuGap.mixedPackingGraph944 (fun v=>projectedDecoratedSupport N M L cutN (D v))

theorem actualProjectedSharedRead_join (i j:V)(x:NativeSite M.val)
    (hi:x∈projectedDecoratedSupport N M L cutN (D i))
    (hj:x∈projectedDecoratedSupport N M L cutN (D j)):
    (actualProjectedDecoratedComponents N M L cutN D).Reachable i j:=by
  by_cases h:i=j
  · subst j; exact SimpleGraph.Reachable.refl _
  · apply SimpleGraph.Adj.reachable
    exact ⟨h,fun hd=>(Finset.disjoint_left.mp hd) hi hj⟩

/-- Fine overlap is sufficient but not necessary: different fine
coordinates in one actual OUTPUT cell already force a join. -/
theorem actualProjectedSameCell_join (i j:V)(x y:FSite N)
    (hi:x∈decoratedSupport N (D i).fine)(hj:y∈decoratedSupport N (D j).fine)
    (he:compoundNativeParent N M L cutN x=compoundNativeParent N M L cutN y):
    (actualProjectedDecoratedComponents N M L cutN D).Reachable i j:=by
  apply actualProjectedSharedRead_join N M L cutN D i j (compoundNativeParent N M L cutN x)
  · exact actualProjectedFineReadMem N M L cutN (D i) x hi
  · rw [he]
    exact actualProjectedFineReadMem N M L cutN (D j) y hj

theorem actualFineDecoratedRefinesProjected:
    actualDecoratedComponents N (fun v=>(D v).fine)≤actualProjectedDecoratedComponents N M L cutN D:=by
  classical
  intro i j h
  obtain ⟨hne,hn⟩:=h
  refine ⟨hne,?_⟩
  intro hd
  apply hn
  rw [Finset.disjoint_left]
  intro x hi hj
  exact (Finset.disjoint_left.mp hd)
    (actualProjectedFineReadMem N M L cutN (D i) x hi)
    (actualProjectedFineReadMem N M L cutN (D j) x hj)

theorem actualProjectedDeletedSlot_join (i j:V)(p:Paper.Component N)
    (hi:p∈(D i).fine.comparisonDeletedSlots)(hj:p∈(D j).fine.slots):
    (actualProjectedDecoratedComponents N M L cutN D).Reachable i j:=
  actualProjectedSameCell_join N M L cutN D i j (Paper.fineSite p.1) (Paper.fineSite p.1)
    (decorated_deleted_mem N _ _ hi) (decorated_slot_mem N _ _ hj) rfl

#print axioms actualProjectedFineReadMem
#print axioms actualProjectedSameCell_join
#print axioms actualFineDecoratedRefinesProjected
#print axioms actualProjectedDeletedSlot_join
end Step17Source.Occupied.HardTwo
