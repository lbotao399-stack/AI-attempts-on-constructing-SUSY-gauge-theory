import EuhClaim
import FdTarget
import FdEnergyClaim
import ToVSClaim
import PuClaim
import GsClaim

/-!
# Positive time, compact field tests and weak insertions on one Hilbert space
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open EuclideanEnergy FieldReconstruction
namespace CommonReconstruction
variable {T : Theory}

structure Tests (T : Theory) {ι : Type} (U : ℝ → T.H →L[ℂ] T.H)
    (E : ι → T.H) (W : Submodule ℂ T.U.smooth) : Prop where
  continuation : Continuation T U
  fixed : ∀ t, 0 < t → U t T.Ω = (T.Ω : T.H)
  dense : Dense (Submodule.span ℂ (range E) : Set T.H)
  insertions : EuclideanTotal.Reconstructed T E
  test_dense : LocalCore.Total T.U W
  test_core : LocalCore.Stable T.U W ∨ Core T W
  bound : Bound T
  star : WeakStar T W
  move : WeakMove T W

def Output (T : Theory) (U : ℝ → T.H →L[ℂ] T.H) (W : Submodule ℂ T.U.smooth) : Prop :=
  Seed T ∧ EnergyBound T ∧ Regular T W ∧ Commutator T ∧
  (∀ B : T.U.BorelCalculus, ∀ t, 0 < t → U t = B.read (heat t)) ∧
  (∀ v k, ∀ ε > 0, ∃ w ∈ T.localVectors, ‖(T.U.energy k (v-w) : T.H)‖ < ε) ∧
  ((∀ n, FiniteDimensional ℂ (T.dim n)) → (∀ V, ∃ n, V ∈ T.dim n) →
    TopologicalSpace.SeparableSpace T.H)

def SeedClaim : Prop :=
  ∀ {T : Theory} {ι : Type} {U : ℝ → T.H →L[ℂ] T.H} {E : ι → T.H}
    {W : Submodule ℂ T.U.smooth}, Tests T U E W → Output T U W

def SectorClaim : Prop :=
  ∀ {T : Theory} {ι : Type} {U : ℝ → T.H →L[ℂ] T.H} {E : ι → T.H}
    {W : Submodule ℂ T.U.smooth}, Tests T U E W → ‖(T.Ω : T.H)‖ = 1 →
    ∀ Y : Submodule ℂ T.U.smooth, LocalCore.Total T.U Y → WeakLorentz T Y → WeakLocal T Y →
    Output T U W ∧ LorentzCorner.Covariant T ∧ Graded T ∧
    (SectorPurity.Extreme T ↔ SectorPurity.Cluster T) ∧
    ∃ (X : Type) (t : TopologicalSpace X) (m : MeasurableSpace X), SectorSpectrum.Model T X t m

#print axioms CommonReconstruction.Tests
#print axioms CommonReconstruction.Output
#print axioms CommonReconstruction.SeedClaim
#print axioms CommonReconstruction.SectorClaim
end CommonReconstruction
