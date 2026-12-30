import TwnClaim

/-!
# Testing for scalar fields from compressed mixture readings on measurable central events
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open scoped NNReal ENNReal
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors
open TopologicalSpace
namespace ReconstructedSectors
variable {T : Theory}

abbrev Sample (T : Theory) := Test × Combo T × Combo T

def CompactSample (j : Sample T) : Prop :=
  HasCompactSupport j.1 ∧ j.2.1 ∈ cpt T ∧ j.2.2 ∈ cpt T

def smearMass (h : Test) : ℂ :=
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  ∫ x, h x

def eventValue (C : Central T) (E : Set C.Λ) (j : Sample T) (b : T.L × ℂ) : ℂ :=
  ⟪pkt (whole T) j.2.1,C.R E (T.field b.1 j.1 (vec (whole T) j.2.2))⟫_ℂ -
    (b.2 * smearMass j.1) * ⟪pkt (whole T) j.2.1,C.R E (pkt (whole T) j.2.2)⟫_ℂ

def EventTable (C : Central T) {A : Set (Sample T)}
    (r : A → C.Λ → (T.L × ℂ) →ₗ[ℂ] ℂ) : Prop :=
  ∀ j b, Integrable (fun x => r j x b) C.μ ∧
    ∀ E, MeasurableSet E → ∫ x in E, r j x b ∂C.μ = eventValue C E j.val b

def Separates {ι : Type} (T : Theory) (r : ι → (T.L × ℂ) →ₗ[ℂ] ℂ) : Prop :=
  ∀ n, ∃ s : Finset ι, ∀ V ∈ T.dim n, ∀ c : ℂ, (∀ j ∈ s, r j (V,c) = 0) → V = 0

def FiniteTests (C : Central T) : Prop :=
  ∃ A : Set (Sample T), A.Countable ∧ (∀ j ∈ A, CompactSample j) ∧
    ∃ r : A → C.Λ → (T.L × ℂ) →ₗ[ℂ] ℂ, EventTable C r ∧
      ∀ᵐ x ∂C.μ, Separates T (fun j => r j x)

def ScalarClaim : Prop :=
  ∀ {T : Theory}, LabelSpaces T → Fields T → ∀ {C : Central T} {F : C.Λ → Sector T},
    Fibres C F → (FiniteTests C ↔ ∀ᵐ a ∂C.μ, NoNumber (F a).theory)

#print axioms ReconstructedSectors.Sample
#print axioms ReconstructedSectors.CompactSample
#print axioms ReconstructedSectors.smearMass
#print axioms ReconstructedSectors.eventValue
#print axioms ReconstructedSectors.EventTable
#print axioms ReconstructedSectors.Separates
#print axioms ReconstructedSectors.FiniteTests
#print axioms ReconstructedSectors.ScalarClaim
end ReconstructedSectors
