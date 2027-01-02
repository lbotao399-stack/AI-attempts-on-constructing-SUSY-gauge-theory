import ActualFirstHeldAuthorPrimitiveBindings432
import Step05ActualSelectedPostWickNumericalDifference432

/-! Source-only actual post-role normalization. The physical held
matrix's geometric path keep comes before the adjoint color index.
The existing numbered D/SL key already specifies its entire post-Wick
numeric factor. It has one independent choice (Unit), not an arbitrary
outside completion. Other original role sources remain supplied by
their own physical registrars. No native replay. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851
open OriginalActualCompletePathMatrix948
open Paper.ActualAuthorGeneratedExteriorRead432
open XuGap.ActualWickOrderedRecords851 XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators

section PhysicalBlock
variable {Z I J A B Read : Type}
variable (P : Z → ActualCountableColorPath I J Read) (z0 : Z)
variable (ident : ActualHeldPhysicalPathIdentity P z0)
variable (keep : ∀ i j, Finset ((P z0).Path i j))

/-- Literal source-side full adjoint color block of the actual held
family. This is the very same finite keep, indexed by external spin
sites, and every external color pair is admitted geometrically. -/
def actualHeldFullPostColorJan02 :
    ActualHeldPathFamily Z (I × Fin 3) (J × Fin 3) :=
  actualPhysicalHeldFamily P z0 ident id id keep

theorem actualHeldFullPostColorCoeffJan02
    (z : Z) (i : I) (j : J) (a b : Fin 3) (p : keep i j) :
    (actualHeldFullPostColorJan02 P z0 ident keep).coeff z (i,a) (j,b) p =
      (P z).coeff i j (ident.shape z i j p.val) a b := rfl

theorem actualHeldFullPostColorWeightJan02
    (i : I) (j : J) (a b : Fin 3) (p : keep i j) :
    (actualHeldFullPostColorJan02 P z0 ident keep).shape.weight (i,a) (j,b) p =
      (P z0).weight i j p.val := rfl

/-- Actual author slot reads are the same full fiber through the
literal existing centered author map. No substitute siteEquiv, path
or coefficient. -/
variable (src : A → I × Fin 3) (dst : B → J × Fin 3)

theorem actualHeldAuthorPostColorCoeffJan02
    (z : Z) (i : A) (j : B) (p : keep (src i).1 (dst j).1) :
    (actualPhysicalHeldFamily P z0 ident src dst keep).coeff z i j p =
      (actualHeldFullPostColorJan02 P z0 ident keep).coeff z (src i) (dst j) p := rfl

theorem actualHeldAuthorPostColorWeightJan02
    (i : A) (j : B) (p : keep (src i).1 (dst j).1) :
    (actualPhysicalHeldFamily P z0 ident src dst keep).shape.weight i j p =
      (actualHeldFullPostColorJan02 P z0 ident keep).shape.weight (src i) (dst j) p := rfl

/-- Complete physical path read at every color entry is the same
geometric root's true declared read list, before later physical
endpoint site tokens. The existing held identity supplies actual
between-chart read agreement, not numerical equality. -/
def actualHeldPostColorReadsJan02
    (z : Z) (i : I) (j : J) (_a _b : Fin 3) (p : keep i j) : List Read :=
  (P z).reads i j (ident.shape z i j p.val)

theorem actualHeldPostColorReadsBaseJan02
    (z : Z) (i : I) (j : J) (a b : Fin 3) (p : keep i j) :
    actualHeldPostColorReadsJan02 P z0 ident keep z i j a b p =
      (P z0).reads i j p.val :=
  ident.reads z i j p.val
end PhysicalBlock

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

/-- Exact same post-role cases as actualPostWickScalar432 and
actualPostWickWord432; non-post role source stays separate. -/
def actualIsDeterministicPostRoleJan02 (i : Key) : Bool :=
  match i.1 with
  | .inr (.inr (.inr ⟨.inr (.inl _),_⟩)) => true
  | .inr (.inr (.inr ⟨.inr (.inr _),_⟩)) => true
  | _ => false

/-- The true numbered post path key has no extra independent source
choice. This deliberately defines the corrected independent roster;
it does not identify arbitrary previously supplied outside labels
with a singleton. Actual other role sources are preserved. -/
def ActualDeterministicPostSourceJan02 (other : Key → Type) (i : Key) : Type :=
  if actualIsDeterministicPostRoleJan02 D SLog mult Bset Kset O i then Unit
  else other i

instance actualDeterministicPostSourceFiniteJan02
    (other : Key → Type) [∀i,Fintype (other i)] (i : Key) :
    Fintype (ActualDeterministicPostSourceJan02 D SLog mult Bset Kset O other i) := by
  classical
  unfold ActualDeterministicPostSourceJan02
  split <;> infer_instance

theorem actualDeterministicPostSourceUnitJan02
    (other : Key → Type) (i : Key)
    (hi : actualIsDeterministicPostRoleJan02 D SLog mult Bset Kset O i = true) :
    ActualDeterministicPostSourceJan02 D SLog mult Bset Kset O other i = Unit := by
  simp [ActualDeterministicPostSourceJan02,hi]

theorem actualDeterministicNonPostSourceJan02
    (other : Key → Type) (i : Key)
    (hi : actualIsDeterministicPostRoleJan02 D SLog mult Bset Kset O i = false) :
    ActualDeterministicPostSourceJan02 D SLog mult Bset Kset O other i = other i := by
  simp [ActualDeterministicPostSourceJan02,hi]

def actualNormalizedPostNumericJan02
    (other : Key → Type) (h : ℝ) (i : Key)
    (_q : ActualDeterministicPostSourceJan02 D SLog mult Bset Kset O other i) :
    GraphExt G :=
  actualPostWickScalar432 D SLog mult Bset Kset O h D.coef SLog.coef i •
    actualPostWickWord432 D SLog mult Bset Kset O i

theorem actualNormalizedPostNumericExactJan02
    (other : Key → Type) (h : ℝ) (i : Key)
    (q : ActualDeterministicPostSourceJan02 D SLog mult Bset Kset O other i) :
    actualNormalizedPostNumericJan02 D SLog mult Bset Kset O other h i q =
      actualSelectedPostWickOccurrence D SLog mult Bset Kset O h i :=
  (actualPostWickShapeScalarExact432 D SLog mult Bset Kset O h i).symm

end OriginalPost
end Step17Source.Occupied.Marked
