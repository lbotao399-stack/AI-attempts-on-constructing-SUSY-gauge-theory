import FdTraceClaim
import EbYClaim

/-!
# Raw sharp-time estimates at dyadic slabs, before taking the null quotient
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue InsertionEstimate WordEstimate ChiralValues
open scoped NNReal
open WordShift SlabTransfer OsReflection
namespace FieldReconstruction
variable {T : Theory} {I : Type}

def gramSize (G : I → I → ℂ) (x : I →₀ ℂ) : ℝ := Real.sqrt (OsReflection.form G x x).re

def GridThermal (C : ℝ≥0 → I → I) (E : I → T.U.smooth) (J : T.L →ₗ[ℂ] SchwartzMap (Fin 3 → ℝ) ℂ →ₗ[ℂ] I → I → ℂ) : Prop :=
  ∀ V, ∃ (j N : ℕ) (D : ℝ), 0 ≤ D ∧
    ∀ g, Sharp C E (J V g) (D * gridMass j g) N

def RawThermal (G : I → I → ℂ) (C : ℝ≥0 → I → I) (J : T.L →ₗ[ℂ] SchwartzMap (Fin 3 → ℝ) ℂ →ₗ[ℂ] I → I → ℂ) : Prop :=
  ∀ V, ∃ (j N : ℕ) (D : ℝ), 0 ≤ D ∧ ∀ g n x y,
    ‖OsReflection.form (J V g) (shift C (step n) y) (shift C (step n) x)‖ ≤
      D * gridMass j g * (scale n ^ N)⁻¹ * gramSize G x * gramSize G y

def gridShift (x : Fin 3 → ℝ) : tangent := ⟨planeEmbed x,embed_zero x⟩

def GridTransport (P : tangent → I → I) (J : T.L →ₗ[ℂ] SchwartzMap (Fin 3 → ℝ) ℂ →ₗ[ℂ] I → I → ℂ) : Prop :=
  ∀ x V (g h : SchwartzMap (Fin 3 → ℝ) ℂ), HasCompactSupport g →
    (∀ y, h (y+x) = g y) → ∀ i j,
    J V h (P (gridShift x) j) (P (gridShift x) i) = J V g j i

def GridOperators (E : I → T.U.smooth) (J : T.L →ₗ[ℂ] SchwartzMap (Fin 3 → ℝ) ℂ →ₗ[ℂ] I → I → ℂ) : Prop :=
  SpatialBound E J ∧ FiniteBound E (traceKernel J) ∧
    ∃! A : MatrixForm T, Matches E (traceKernel J) A ∧ SharpBound A ∧
      ∃! F : OperatorField T, PlaneField E A F

def DyadicGridClaim : Prop :=
  ∀ {T : Theory} (B : T.U.BorelCalculus) {I : Type} (C : ℝ≥0 → I → I)
    (E : I → T.U.smooth) (J : T.L →ₗ[ℂ] SchwartzMap (Fin 3 → ℝ) ℂ →ₗ[ℂ] I → I → ℂ), T.U.SpectrumIn forwardCone →
    ShiftedWords B C E → Retreat C → GridThermal C E J → SpatialBound E J

def DyadicFieldClaim : Prop :=
  ∀ {T : Theory} (B : T.U.BorelCalculus) {I : Type} (C : ℝ≥0 → I → I)
    (E : I → T.U.smooth) (J : T.L →ₗ[ℂ] SchwartzMap (Fin 3 → ℝ) ℂ →ₗ[ℂ] I → I → ℂ), T.U.SpectrumIn forwardCone →
    Dense (Submodule.span ℂ (Set.range fun i => (E i : T.H)) : Set T.H) →
    ShiftedWords B C E → Retreat C → GridThermal C E J →
    SpatialStar J → SpatialMove E J → GridOperators E J

#print axioms FieldReconstruction.gramSize
#print axioms FieldReconstruction.GridThermal
#print axioms FieldReconstruction.RawThermal
#print axioms FieldReconstruction.gridShift
#print axioms FieldReconstruction.GridTransport
#print axioms FieldReconstruction.GridOperators
#print axioms FieldReconstruction.DyadicGridClaim
#print axioms FieldReconstruction.DyadicFieldClaim
end FieldReconstruction
