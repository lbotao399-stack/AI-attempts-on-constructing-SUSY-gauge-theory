import ActualFirstHardTwoOwnerInput432
import ActualComparisonDistinctKeySource432
import XuGap.OriginalMixedPackingComponents944

/-! Original Integrand §3 actual joined supports: add complete
path vertices, slot sites, tags, negative tests, Gaussian windows
and selected repair/rotation dependencies BEFORE components.
No deletion of read support when comparison CAR deletes slots.
No global product measure claim. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
variable (N : ℕ+)

abbrev FSite := Paper.Lattice (N*2)

def fineLinkSites (e : FineLink N) : Finset (FSite N) :=
  {e.1,e.1+Paper.unitStep e.2}

def finePathSites (l : List (FineLink N)) : Finset (FSite N) :=
  (l.map (fineLinkSites N)).foldr (·∪·) ∅

theorem finePathSite_mem (l : List (FineLink N)) (e : FineLink N)
    (he:e∈l) (x : FSite N) (hx:x∈fineLinkSites N e) :
    x∈finePathSites N l := by
  induction l with
  | nil=>simp at he
  | cons a l ih=>
    simp only [List.mem_cons] at he
    rcases he with rfl|h
    · exact Finset.mem_union_left _ hx
    · exact Finset.mem_union_right _ (ih h)

/-- Actual fine paths of MID link read include both fine half-links
and all incident endpoints. Inverse orientation has same support. -/
def hardReadSites (e : CoarseLink N) : Finset (FSite N) :=
  finePathSites N [firstLink N e,secondLink N e]

theorem hardRead_root_mem (e : CoarseLink N) :
    Paper.fineSite e.1 ∈ hardReadSites N e := by
  apply finePathSite_mem N _ (firstLink N e) (by simp)
  simp [fineLinkSites,firstLink]

/-- Complete decorated occurrence roster, with actual full support
categories. Each list is supplied by the actual chosen sector;
negative and omitted test queries are NOT treated as absent reads. -/
structure ActualDecoratedRead (N : ℕ+) where
  base : Finset (FSite N)
  finePaths : List (List (FineLink N))
  midReads : List (CoarseLink N)
  slots : List (Paper.Component N)
  comparisonDeletedSlots : List (Paper.Component N)
  positiveTests : Finset (FSite N)
  negativeTests : Finset (FSite N)
  priorityReads : Finset (FSite N)
  repairReads : Finset (FSite N)
  tagLawReads : Finset (FSite N)
  windowReads : Finset (FSite N)
  frozenReads : Finset (FSite N)

def decoratedSupport (D : ActualDecoratedRead N) : Finset (FSite N) :=
  D.base ∪ (D.finePaths.map (finePathSites N)).foldr (·∪·) ∅ ∪
    (D.midReads.map (hardReadSites N)).foldr (·∪·) ∅ ∪
    (D.slots.map fun s=>Paper.fineSite s.1).toFinset ∪
    (D.comparisonDeletedSlots.map fun s=>Paper.fineSite s.1).toFinset ∪
    D.positiveTests ∪ D.negativeTests ∪ D.priorityReads ∪ D.repairReads ∪
    D.tagLawReads ∪ D.windowReads ∪ D.frozenReads

theorem decorated_negative_mem (D : ActualDecoratedRead N) (x : FSite N)
    (hx : x∈D.negativeTests) : x∈decoratedSupport N D := by
  simp [decoratedSupport,hx]

theorem decorated_deleted_mem (D : ActualDecoratedRead N) (p : Paper.Component N)
    (hp:p∈D.comparisonDeletedSlots) : Paper.fineSite p.1∈decoratedSupport N D := by
  simp [decoratedSupport,List.mem_map_of_mem hp]

theorem decorated_slot_mem (D : ActualDecoratedRead N) (p : Paper.Component N)
    (hp:p∈D.slots) : Paper.fineSite p.1∈decoratedSupport N D := by
  simp [decoratedSupport,List.mem_map_of_mem hp]

variable {V : Type*} (D : V→ActualDecoratedRead N)

def actualDecoratedComponents := XuGap.mixedPackingGraph944 (fun v=>decoratedSupport N (D v))

/-- Any true shared read forces the same connected component, even
when its associated comparison letter is deleted later. This is
used for actual send/accept target and repeated signed-coordinate
closure, not an assumption that arbitrary nonlocal c was zero. -/
theorem actualSharedRead_join (i j : V) (x : FSite N)
    (hi:x∈decoratedSupport N (D i)) (hj:x∈decoratedSupport N (D j)) :
    (actualDecoratedComponents N D).Reachable i j := by
  by_cases h:i=j
  · subst j
    exact SimpleGraph.Reachable.refl _
  · apply SimpleGraph.Adj.reachable
    exact ⟨h,fun hd=>(Finset.disjoint_left.mp hd) hi hj⟩

theorem actualRepeatedSlot_join (i j : V) (p : Paper.Component N)
    (hi:p∈(D i).comparisonDeletedSlots) (hj:p∈(D j).slots) :
    (actualDecoratedComponents N D).Reachable i j :=
  actualSharedRead_join N D i j (Paper.fineSite p.1)
    (decorated_deleted_mem N _ _ hi) (decorated_slot_mem N _ _ hj)

/-- A send's concrete target coordinate appears in its read roster;
the acceptor's occurrence carries that same target. Therefore its
complete physical target never crosses the actual support component. -/
theorem actualSendAccept_join (sender acceptor : V) (target : Paper.Component N)
    (hSend:target∈(D sender).slots)(hAccept:target∈(D acceptor).slots) :
    (actualDecoratedComponents N D).Reachable sender acceptor :=
  actualSharedRead_join N D sender acceptor (Paper.fineSite target.1)
    (decorated_slot_mem N _ _ hSend) (decorated_slot_mem N _ _ hAccept)

#print axioms hardRead_root_mem
#print axioms decorated_negative_mem
#print axioms actualSharedRead_join
#print axioms actualSendAccept_join
end Step17Source.Occupied.HardTwo
