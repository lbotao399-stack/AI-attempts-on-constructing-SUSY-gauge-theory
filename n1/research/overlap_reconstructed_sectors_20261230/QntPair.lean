import QntClaim

/-!
# One twisted lower bound for every selected normalized chiral coefficient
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
open LatticeDag.Split LatticeDag.Construct LatticeDag.BoundsSplit
namespace ReconstructedSectors
variable {T : Theory}

open LatticeGap.Xi LatticeDag.Xi

variable {P : Programme}

def Calibrated (X : Auxiliary P) (s : Selection P.R) (c : ℝ) : Prop :=
  ∃ V z, PlusExact X V ∧ (P.limit s).read V = z • (P.limit s).T.φ ∧
    ∃ b : ℂ, c ≤ (z * (z * b)).re ∧
      ∀ S ξ, LatticeGap.RingAt (P.limit s).T S ξ → b = ξ * smearMass X.f * smearMass X.g

def PairClaim : Prop :=
  ∀ {P : Programme} {X : Auxiliary P}, P.Tie → TwistedPair X → PeriodicFunctionalTiny X →
    (∃ V, PlusExact X V ∧ ∀ s, EnergyZero (P.limit s).T →
      ∃ z : ℂ, (P.limit s).read V = z • (P.limit s).T.φ) →
    EuclideanSymmetry P →
    ∃ c : ℝ, 0 < c ∧ ∀ s, EnergyZero (P.limit s).T →
      LabelClauses (P.limit s).T → Operators (P.limit s).T → Calibrated X s c

#print axioms ReconstructedSectors.Calibrated
#print axioms ReconstructedSectors.PairClaim
end ReconstructedSectors
