import FdSharpClaim

/-!
# All output energy orders require only the sharp-time trace and its bound
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
open InsertionEstimate
namespace FieldReconstruction
variable {T : Theory}

def SharpOrderClaim : Prop :=
  ∀ {T : Theory} (A : MatrixForm T), T.U.SpectrumIn forwardCone →
    TraceZero A → SharpBound A → ∃! S : MatrixForm T, Smears A S ∧
      (∀ V N m, Bilateral T A V N m → ∀ k, GraphOrder T S V (N+m) k) ∧
      ∃! F : OperatorField T, Represents T S F ∧ EnergyRule T F ∧
        Bound (withField T F) ∧ EnergyBound (withField T F) ∧
        (MatrixStar A → Adjoints (withField T F)) ∧
        ((∀ x : E4, x 0 = 0 → Preserves A x) → Translations (withField T F))

#print axioms FieldReconstruction.SharpOrderClaim
end FieldReconstruction
