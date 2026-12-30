import FdSharpClaim
import EbWClaim

/-!
# Single sharp-time insertions on a family of positive-time words
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
open InsertionEstimate WordEstimate
namespace FieldReconstruction
variable {T : Theory} {I : Type}

def PlaneTrace (K : Kernel T I) : Prop :=
  ∀ V (f g : Test), (∀ x : E4, x 0 = 0 → f x = g x) → K V f = K V g

def PlaneStar (K : Kernel T I) : Prop :=
  ∀ V (f : Test), HasCompactSupport f → ∀ i j, K V f j i =
    conj (K (T.star V) (Deriv.cj f) i j)

def PlaneMove (E : I → T.U.smooth) (K : Kernel T I) : Prop :=
  ∀ x : E4, x 0 = 0 → ∃ a : I → I,
    (∀ i, E (a i) = T.U.move x (E i)) ∧ ∀ V (f : Test), HasCompactSupport f →
      ∀ i j, K V (Deriv.tr x f) (a j) (a i) = K V f j i

def PlaneExtension : Prop :=
  ∀ {T : Theory} {I : Type} (E : I → T.U.smooth) (K : Kernel T I),
    Core T (Submodule.span ℂ (Set.range E)) → FiniteBound E K →
    ∃! A : MatrixForm T, Matches E K A ∧ SharpBound A ∧
      (PlaneTrace K ↔ TraceZero A) ∧ (PlaneStar K ↔ MatrixStar A) ∧
      (PlaneMove E K → ∀ x : E4, x 0 = 0 → Preserves A x)

def PlaneField (E : I → T.U.smooth) (A : MatrixForm T) (F : OperatorField T) : Prop :=
  let S := withField T F
  (∀ V f v w, Integrable (realSlice A V f v w) ∧
    ⟪(w : T.H),(F V f v : T.H)⟫_ℂ = ∫ t, realSlice A V f v w t) ∧
  Bound S ∧ Adjoints S ∧ Translations S ∧ Commutator S ∧ EnergyBound S ∧
    Regular S (Submodule.span ℂ (Set.range E))

def PlaneClaim : Prop :=
  ∀ {T : Theory} {I : Type} (E : I → T.U.smooth) (K : Kernel T I),
    T.U.SpectrumIn forwardCone → Core T (Submodule.span ℂ (Set.range E)) →
    FiniteBound E K → PlaneTrace K → PlaneStar K → PlaneMove E K →
    ∃! A : MatrixForm T, Matches E K A ∧ SharpBound A ∧
      ∃! F : OperatorField T, PlaneField E A F

#print axioms FieldReconstruction.PlaneTrace
#print axioms FieldReconstruction.PlaneStar
#print axioms FieldReconstruction.PlaneMove
#print axioms FieldReconstruction.PlaneExtension
#print axioms FieldReconstruction.PlaneField
#print axioms FieldReconstruction.PlaneClaim
end FieldReconstruction
