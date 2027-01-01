import ActualOccupiedPhysicalGraphAndLogBanks432

/-! Bind actual selected Wick route vertices to the SAME physical
gas component roster, retaining original mandatory B and original K
exactly. Route keys are determined by the already chosen actual
assignment, never extra independently selectable optional labels or
compulsory seed penalties. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators
variable {N M:ℕ+}

def emptyActualDecoratedRead:ActualDecoratedRead N:=
  ⟨∅,[],[],[],[],∅,∅,∅,∅,∅,∅,∅⟩

def unionActualDecoratedRead (A B:ActualDecoratedRead N):ActualDecoratedRead N where
  base:=A.base∪B.base
  finePaths:=A.finePaths++B.finePaths
  midReads:=A.midReads++B.midReads
  slots:=A.slots++B.slots
  comparisonDeletedSlots:=A.comparisonDeletedSlots++B.comparisonDeletedSlots
  positiveTests:=A.positiveTests∪B.positiveTests
  negativeTests:=A.negativeTests∪B.negativeTests
  priorityReads:=A.priorityReads∪B.priorityReads
  repairReads:=A.repairReads∪B.repairReads
  tagLawReads:=A.tagLawReads∪B.tagLawReads
  windowReads:=A.windowReads∪B.windowReads
  frozenReads:=A.frozenReads∪B.frozenReads

def emptyActualOutputDecoratedRead:ActualOutputDecoratedRead N M:=
  ⟨emptyActualDecoratedRead,∅⟩

def unionActualOutputDecoratedRead (A B:ActualOutputDecoratedRead N M):ActualOutputDecoratedRead N M:=
  ⟨unionActualDecoratedRead A.fine B.fine,A.output∪B.output⟩

theorem actualReadFold_append {X:Type}[DecidableEq X](A B:List (Finset X)):
    (A++B).foldr (·∪·) ∅=A.foldr (·∪·) ∅∪B.foldr (·∪·) ∅:=by
  induction A with
  | nil=>simp
  | cons a A ih=>simp [ih,Finset.union_assoc]

theorem actualUnionDecorated_support (A B:ActualDecoratedRead N):
    decoratedSupport N (unionActualDecoratedRead A B)=decoratedSupport N A∪decoratedSupport N B:=by
  simp only [decoratedSupport,unionActualDecoratedRead,List.map_append,
    List.toFinset_append,actualReadFold_append]
  ac_rfl

theorem actualUnionProjected_support (L:ℕ)(cutN:Paper.Lattice N)
    (A B:ActualOutputDecoratedRead N M):
    projectedDecoratedSupport N M L cutN (unionActualOutputDecoratedRead A B)=
      projectedDecoratedSupport N M L cutN A∪projectedDecoratedSupport N M L cutN B:=by
  simp [projectedDecoratedSupport,unionActualOutputDecoratedRead,
    actualUnionDecorated_support,Finset.image_union,Finset.union_assoc,
    Finset.union_comm,Finset.union_left_comm]

variable {Seed K Optional:Type*}[DecidableEq Seed][DecidableEq K][DecidableEq Optional]
variable (S:ActualFiniteGasSelection (Seed:=Seed)(K:=K)(Optional:=Optional))(n:ℕ)

def actualWickAugmentedBank :ActualFiniteGasSelection (Seed:=Seed)(K:=K)(Optional:=Optional⊕Fin n) where
  mandatorySeed:=S.mandatorySeed
  incomingK:=S.incomingK
  optional:=S.optional.image Sum.inl∪Finset.univ.image Sum.inr

def actualWickAugmentedOldKey (k:ActualSelectedGasKey S):
    ActualSelectedGasKey (actualWickAugmentedBank S n):=by
  classical
  rcases k with ⟨k,hk⟩
  rcases k with b|⟨k|o⟩
  · exact ⟨.inl b,by simpa [actualGasSelectedBank,actualWickAugmentedBank] using hk⟩
  · exact ⟨.inr (.inl k),by simpa [actualGasSelectedBank,actualWickAugmentedBank] using hk⟩
  · have ho:o∈S.optional:=by simpa [actualGasSelectedBank] using hk
    exact ⟨.inr (.inr (.inl o)),by simp [actualGasSelectedBank,actualWickAugmentedBank,ho]⟩

def actualWickAugmentedRouteKey (i:Fin n):
    ActualSelectedGasKey (actualWickAugmentedBank S n):=
  ⟨.inr (.inr (.inr i)),by classical simp [actualGasSelectedBank,actualWickAugmentedBank]⟩

/-- Exact actual mandatory seed bank unchanged. Wick route vertices
pay their true row/path weights, not a newly invented seed. -/
theorem actualWickAugmented_required :
    (actualWickAugmentedBank S n).mandatorySeed=S.mandatorySeed:=rfl

theorem actualWickAugmented_incoming :
    (actualWickAugmentedBank S n).incomingK=S.incomingK:=rfl

theorem actualWickAugmented_routeDistinct (i j:Fin n):
    actualWickAugmentedRouteKey S n i=actualWickAugmentedRouteKey S n j↔i=j:=by
  simp [actualWickAugmentedRouteKey]

/-- Decode the geometric key of the already chosen assignment. The
full physical old record is reconstructed with its literal proof of
membership in the original selected set. -/
def actualWickAugmentedDecode (k:ActualSelectedGasKey (actualWickAugmentedBank S n)):
    ActualSelectedGasKey S⊕Fin n:=by
  classical
  rcases k with ⟨k,hk⟩
  rcases k with b|⟨k|⟨o|i⟩⟩
  · exact .inl ⟨.inl b,by simpa [actualGasSelectedBank,actualWickAugmentedBank] using hk⟩
  · exact .inl ⟨.inr (.inl k),by simpa [actualGasSelectedBank,actualWickAugmentedBank] using hk⟩
  · have ho:o∈S.optional:=by simpa [actualGasSelectedBank,actualWickAugmentedBank] using hk
    exact .inl ⟨.inr (.inr o),by simp [actualGasSelectedBank,ho]⟩
  · exact .inr i

def actualWickAugmentedRead (D:ActualSelectedGasKey S→ActualOutputDecoratedRead N M)
    (pathRead:Fin n→ActualOutputDecoratedRead N M)
    (k:ActualSelectedGasKey (actualWickAugmentedBank S n)):ActualOutputDecoratedRead N M:=
  match actualWickAugmentedDecode S n k with
  | .inl v=>D v
  | .inr i=>pathRead i

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualWickAugmented_routeDistinct
