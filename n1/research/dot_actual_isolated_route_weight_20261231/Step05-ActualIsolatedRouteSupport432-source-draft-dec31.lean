import ActualWickAugmentedGasSelection432
import Mathlib.Tactic

/-! Complete read union of one selected literal physical open
route, including its original raw mark occurrence and actual
target. The route is a geometric vertex and is NOT multiplied
a second time as a new optional physical factor. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators
variable {N M:ℕ+}{Read:Type}

def actualDecoratedReadListUnion432
    (D:Read→ActualOutputDecoratedRead N M)(r:List Read):ActualOutputDecoratedRead N M:=
  (r.map D).foldr unionActualOutputDecoratedRead emptyActualOutputDecoratedRead

theorem actualDecoratedReadListUnion_support432
    (L:ℕ)(cutN:Paper.Lattice N)(D:Read→ActualOutputDecoratedRead N M)(r:List Read):
    projectedDecoratedSupport N M L cutN (actualDecoratedReadListUnion432 D r)=
      (r.map (fun q=>projectedDecoratedSupport N M L cutN (D q))).foldr (·∪·) ∅ := by
  induction r with
  | nil =>
    simp [actualDecoratedReadListUnion432,emptyActualOutputDecoratedRead,
      projectedDecoratedSupport,emptyActualDecoratedRead,decoratedSupport]
  | cons a r ih =>
    simp only [actualDecoratedReadListUnion432,List.map_cons,List.foldr_cons]
    rw [actualUnionProjected_support]
    exact congrArg (fun t=>projectedDecoratedSupport N M L cutN (D a)∪t) ih

def actualIsolatedOpenRead432 (D:Read→ActualOutputDecoratedRead N M)
    (origin:ActualOutputDecoratedRead N M)(r:List Read)(out:NativeSite M.val):
    ActualOutputDecoratedRead N M:=
  unionActualOutputDecoratedRead origin
    (unionActualOutputDecoratedRead (actualDecoratedReadListUnion432 D r)
      {emptyActualOutputDecoratedRead with output:={out}})

theorem actualIsolatedOpenRead_support432 (L:ℕ)(cutN:Paper.Lattice N)
    (D:Read→ActualOutputDecoratedRead N M)
    (origin:ActualOutputDecoratedRead N M)(r:List Read)(out:NativeSite M.val):
    projectedDecoratedSupport N M L cutN (actualIsolatedOpenRead432 D origin r out)=
      projectedDecoratedSupport N M L cutN origin∪
      ((r.map (fun q=>projectedDecoratedSupport N M L cutN (D q))).foldr (·∪·) ∅∪{out}) := by
  unfold actualIsolatedOpenRead432
  rw [actualUnionProjected_support,actualUnionProjected_support,
    actualDecoratedReadListUnion_support432]
  simp [projectedDecoratedSupport,emptyActualOutputDecoratedRead,emptyActualDecoratedRead,decoratedSupport]

variable {Seed K Optional:Type*}[DecidableEq Seed][DecidableEq K][DecidableEq Optional]
variable (S:ActualFiniteGasSelection (Seed:=Seed)(K:=K)(Optional:=Optional))
variable (L:ℕ)(cutN:Paper.Lattice N)
variable (D:ActualSelectedGasKey S→ActualOutputDecoratedRead N M)
variable (pathRead:Fin 1→ActualOutputDecoratedRead N M)
local notation "Bank" => actualWickAugmentedBank S 1
local notation "Route" => actualWickAugmentedRouteKey S 1 0
local notation "R" => actualWickAugmentedRead S 1 D pathRead

theorem actualIsolatedRouteRead432 :
    R Route=pathRead 0 := rfl

/-- An isolated component in the ACTUAL augmented selected graph
has one geometric route vertex. Global old/seed keys may exist
elsewhere; the hypothesis excludes their literal decoded keys only
from this component. -/
theorem actualIsolatedRouteComponent432
    (c:ActualPhysicalComponent N M L cutN Bank R)
    (hRoute:Route∈c.1)
    (hOnlyRoute:∀k∈c.1,∃i:Fin 1,actualWickAugmentedDecode S 1 k=Sum.inr i):
    c.1={Route} := by
  classical
  ext k
  constructor
  · intro hk
    obtain ⟨i,hi⟩:=hOnlyRoute k hk
    rcases k with ⟨k,hk⟩
    rcases k with b | ⟨k | ⟨o|j⟩⟩
    · simp [actualWickAugmentedDecode] at hi
    · simp [actualWickAugmentedDecode] at hi
    · simp [actualWickAugmentedDecode] at hi
    · have hj:j=0:=Subsingleton.elim _ _
      subst j
      exact Finset.mem_singleton.mpr (Subtype.ext rfl)
  · intro hk
    simpa [Finset.mem_singleton.mp hk] using hRoute

theorem actualIsolatedRouteComponentSupport432
    (c:ActualPhysicalComponent N M L cutN Bank R)
    (hRoute:Route∈c.1)
    (hOnlyRoute:∀k∈c.1,∃i:Fin 1,actualWickAugmentedDecode S 1 k=Sum.inr i):
    actualSelectedGasComponentSupport N M L cutN Bank R c.1 =
      projectedDecoratedSupport N M L cutN (pathRead 0) := by
  rw [actualIsolatedRouteComponent432 S L cutN D pathRead c hRoute hOnlyRoute]
  simp [actualSelectedGasComponentSupport,actualIsolatedRouteRead432]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualIsolatedOpenRead_support432
#print axioms Step17Source.Occupied.HardTwo.actualIsolatedRouteComponentSupport432
