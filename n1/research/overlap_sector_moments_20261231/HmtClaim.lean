import HscClaim
import HdtClaim

/-!
# Short-distance hypotheses on the mixture alone
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace SectorMoments

def MixedMoments (P : Programme) : Prop :=
  ∀ s, EnergyZero (P.limit s).T → ∀ n, ∃ (p : Profiles n) (A : Width n → Width n → ℂ),
    Counts n A ∧ MeanLimit (P.limit s).T (labels n) p.h (readings (P.limit s) p) A ∧
    FourLimit (P.limit s).T (labels n) p.h (readings (P.limit s) p) A p.r

def MixedClaim : Prop :=
  ∀ {P : Programme}, (∀ s, EnergyZero (P.limit s).T → Fields (P.limit s).T) →
    MixedMoments P → SectorFreeLimit P

def ChosenClaim : Prop :=
  ∀ {P : Programme} {E : Euclid P}, LatticeFacts P E → Chosen P E →
    MixedMoments P → SectorFreeLimit P

#print axioms SectorMoments.MixedMoments
#print axioms SectorMoments.MixedClaim
#print axioms SectorMoments.ChosenClaim
end SectorMoments
