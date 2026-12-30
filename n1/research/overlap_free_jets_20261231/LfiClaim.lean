import SfrTargets

/-!
# Native all-weight lower bound and field equations
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel SourcedLimits Module
namespace LinearJets

def DimensionClaim : Prop :=
  ∀ n : ℕ, freeM.d n + finrank ℂ ↥(freeNull ⊓ Label.dim n) ≤ finrank ℂ (Label.dim n)

def EquationsClaim : Prop :=
  ∀ {P : Programme} {E : Euclid P}, LatticeFacts P E → Chosen P E →
    P.VacuumEnergyZero → ShortDistanceFrame freeM P → FieldEquations P E

#print axioms LinearJets.DimensionClaim
#print axioms LinearJets.EquationsClaim
end LinearJets
