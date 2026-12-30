import SmpClaim
import FstClaim

/-!
# A single selection and a single central measure suffice
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel SourcedLimits ReconstructedSectors Module
namespace SectorTests

def OneTest (P : Programme) : Prop :=
  ∃ (s : Selection P.R) (C : Central (P.limit s).T), ColumnTests (P.limit s) C

def SelectedClaim : Prop :=
  ∀ {P : Programme} {E : Euclid P}, LatticeFacts P E → Chosen P E → P.VacuumEnergyZero →
    (∀ s, Dynamics (P.limit s).T) → FrameRotation.FixedFrame P →
    (OneTest P ↔ ∃ (s : Selection P.R) (C : Central (P.limit s).T),
      StrongLimit s (P.limit s) C)

def GridClaim : Prop :=
  ∀ {P : Programme} {E : Euclid P}, LatticeFacts P E → Chosen P E → P.VacuumEnergyZero →
    (∀ s, Dynamics (P.limit s).T) → FrameRotation.FixedFrame P → OneTest P →
    FreeRanks ∧ ∃ s : Selection P.R, OnGrid (P.tr.sub s.p s.c s.hp s.hc)

def FromScalingClaim : Prop :=
  ∀ {P : Programme} {E : Euclid P}, LatticeFacts P E → Chosen P E → P.VacuumEnergyZero →
    (∀ s, Dynamics (P.limit s).T) → FrameRotation.FixedFrame P → SectorFreeLimit P →
    ∀ s : Selection P.R, Nonempty (Central (P.limit s).T) ∧
      ∀ C : Central (P.limit s).T, ColumnTests (P.limit s) C

#print axioms SectorTests.OneTest
#print axioms SectorTests.SelectedClaim
#print axioms SectorTests.GridClaim
#print axioms SectorTests.FromScalingClaim
end SectorTests
