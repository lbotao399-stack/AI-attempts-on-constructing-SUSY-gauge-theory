import AvgClaim

/-!
# Localizing the pairing by each central projection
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

def EventPairing (C : Central T) (F : C.Λ → Sector T) : Prop :=
  ∀ {v z : T.H} {w y : ∀ x, (F x).H},
    Smear (family C F) v w → Smear (family C F) z y →
    Integrable (fun x => ⟪w x,y x⟫_ℂ) C.μ ∧
      ∀ E, MeasurableSet E → ∫ x in E, ⟪w x,y x⟫_ℂ ∂C.μ = ⟪v,C.R E z⟫_ℂ

def EventClaim : Prop :=
  ∀ {T : Theory} {C : Central T} {F : C.Λ → Sector T}, Fields T → Fibres C F → EventPairing C F

#print axioms ReconstructedSectors.EventPairing
#print axioms ReconstructedSectors.EventClaim
end ReconstructedSectors
