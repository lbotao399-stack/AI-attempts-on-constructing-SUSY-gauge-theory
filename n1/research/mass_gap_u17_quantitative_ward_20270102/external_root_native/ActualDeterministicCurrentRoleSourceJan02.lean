import ActualDeterministicPostRoleSourceJan02

/-! Source-only original current scalar/mandatory independent source.
A current B owner or O ticket has no extra independent source choice.
The true selected default rare representative remains in the separate
original ordered prefix registry, and actual inherited E/K unchanged.
No native replay. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851
open OriginalActualCompletePathMatrix948
open Paper.ActualAuthorGeneratedExteriorRead432
open XuGap.ActualWickOrderedRecords851 XuGap.ActualExteriorCoefficientRead851
section OriginalPost
variable {G : Type} [Fintype G] [LinearOrder G] [DecidableEq G]
variable [LinearOrder (EndLabel G)]
variable (D SLog : PathMatrix G G)
local instance : Fintype (ActualPostGraphKey D) := by
  letI : ∀p q:G,Fintype (D.Path p q) := D.finite
  infer_instance
local instance : Fintype (ActualClosedScalarKey SLog) := by
  letI : ∀p:G,Fintype (SLog.Path p p) := fun p => SLog.finite p p
  infer_instance
local instance : DecidableEq (ActualPostGraphKey D) := Classical.decEq _
local instance : DecidableEq (ActualClosedScalarKey SLog) := Classical.decEq _
variable {Old Seed K Optional : Type} [Fintype Old] [DecidableEq Old]
  [DecidableEq Seed] [DecidableEq K] [DecidableEq Optional]
variable (mult : ActualStageExponentKey D SLog Old → ℕ)
variable (Bset : Finset Seed) (Kset : Finset K) (O : Finset Optional)
local notation "Bank" => actualOccupiedSelectedBank mult Bset Kset O
local notation "Key" => ActualSelectedGasKey Bank

/-- Same literal current-role constructors as the global current
packet dispatcher: the whole mandatory owner and one optional ticket. -/
def actualIsDeterministicCurrentRoleJan02 (i : Key) : Bool :=
  match i.val with
  | .inl _ => true
  | .inr (.inr (.inl _)) => true
  | _ => false

/-- B/O have one independent source. For non-current keys keep
the exact previous post D/SL normalization, and for E/K keep their
true inherited source. Default and E companion prefix ordinals,
regional words, basis chain and Wick assignments remain separate. -/
def ActualDeterministicCurrentPostSourceJan02
    (other : Key → Type) (i : Key) : Type :=
  if actualIsDeterministicCurrentRoleJan02 D SLog mult Bset Kset O i
  then Unit
  else ActualDeterministicPostSourceJan02 D SLog mult Bset Kset O other i

instance actualDeterministicCurrentPostSourceFiniteJan02
    (other : Key → Type) [∀i,Fintype (other i)] (i : Key) :
    Fintype (ActualDeterministicCurrentPostSourceJan02 D SLog mult Bset Kset O other i) := by
  classical
  unfold ActualDeterministicCurrentPostSourceJan02
  split <;> infer_instance

theorem actualDeterministicCurrentSourceUnitJan02
    (other : Key → Type) (i : Key)
    (hi : actualIsDeterministicCurrentRoleJan02 D SLog mult Bset Kset O i = true) :
    ActualDeterministicCurrentPostSourceJan02 D SLog mult Bset Kset O other i = Unit := by
  simp [ActualDeterministicCurrentPostSourceJan02,hi]

theorem actualDeterministicCurrentPostSourceOldJan02
    (other : Key → Type) (i : Key)
    (hi : actualIsDeterministicCurrentRoleJan02 D SLog mult Bset Kset O i = false) :
    ActualDeterministicCurrentPostSourceJan02 D SLog mult Bset Kset O other i =
      ActualDeterministicPostSourceJan02 D SLog mult Bset Kset O other i := by
  simp [ActualDeterministicCurrentPostSourceJan02,hi]

theorem actualDeterministicCurrentSourceSingletonJan02
    (other : Key → Type) (i : Key)
    (hi : actualIsDeterministicCurrentRoleJan02 D SLog mult Bset Kset O i = true)
    (s t : ActualDeterministicCurrentPostSourceJan02 D SLog mult Bset Kset O other i) :
    s = t := by
  have h := actualDeterministicCurrentSourceUnitJan02 D SLog mult Bset Kset O other i hi
  letI : Subsingleton (ActualDeterministicCurrentPostSourceJan02 D SLog mult Bset Kset O other i) :=
    h.symm ▸ (inferInstance : Subsingleton Unit)
  exact Subsingleton.elim _ _

/-- One common source value, not a duplicated numerical factor.
The full original mandatory product and optional value remain
the literal fixed functions of the owner/ticket and chart. -/
def actualCurrentFixedSourceValueJan02
    {X R : Type}
    (value : Key → X → R) (other : Key → Type) (i : Key)
    (_s : ActualDeterministicCurrentPostSourceJan02 D SLog mult Bset Kset O other i)
    (x : X) : R := value i x

end OriginalPost
end Step17Source.Occupied.Marked
