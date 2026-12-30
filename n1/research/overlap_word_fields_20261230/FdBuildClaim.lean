import FdDomainClaim
import EbOrder

/-!
# Construct the field on the common smooth domain from scalar insertions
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

abbrev OperatorField (T : Theory) :=
  T.L →ₗ[ℂ] Test →ₗ[ℂ] Module.End ℂ T.U.smooth

def withField (T : Theory) (F : OperatorField T) : Theory := { T with field := F }

def Represents (T : Theory) (b : MatrixForm T) (F : OperatorField T) : Prop :=
  ∀ V f v w, b V f v w = ⟪(w : T.H),(F V f v : T.H)⟫_ℂ

def ColumnBound (T : Theory) (b : MatrixForm T) : Prop :=
  ∀ V (f : Test) v, ∃ C : ℝ, ∀ w, ‖b V f v w‖ ≤ C * ‖(w : T.H)‖

def EnergyRule (T : Theory) (F : OperatorField T) : Prop :=
  ∀ V f v, T.U.energy 1 (F V f v) =
    F V f (T.U.energy 1 v) + Complex.I • F V (dt 0 f) v

def BuildClaim : Prop :=
  ∀ {T : Theory}, T.U.BorelCalculus → ∀ b : MatrixForm T, WeakTime T b →
    ColumnBound T b → ∃! F : OperatorField T, Represents T b F

def ScalarFieldClaim : Prop :=
  ∀ {T : Theory}, T.U.BorelCalculus → ∀ b : MatrixForm T, WeakTime T b →
    ScalarBound T b → ∃! F : OperatorField T, Represents T b F ∧
      EnergyRule T F ∧ Bound (withField T F)

def AllOrdersClaim : Prop :=
  ∀ {T : Theory}, T.U.BorelCalculus → ∀ b : MatrixForm T, WeakTime T b →
    (∀ V, ∃ N, ∀ k, GraphOrder T b V N k) →
    ∃! F : OperatorField T, Represents T b F ∧ EnergyRule T F ∧ EnergyBound (withField T F)

#print axioms FieldReconstruction.OperatorField
#print axioms FieldReconstruction.withField
#print axioms FieldReconstruction.Represents
#print axioms FieldReconstruction.ColumnBound
#print axioms FieldReconstruction.EnergyRule
#print axioms FieldReconstruction.BuildClaim
#print axioms FieldReconstruction.ScalarFieldClaim
#print axioms FieldReconstruction.AllOrdersClaim
end FieldReconstruction
