import LvtAllClaim

/-!
# A local rank bound with derivative-normalized smooth profiles
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace LocalVacuumTests

open SmoothProfiles LevelReadings VacuumTestsFree
open Function
variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}
variable {U V : Label} {m n : ℕ} {w : Window} {O : Set E4} {x y : E4}
open PointProfiles Recon
variable {R : Reference} {J : Label.dim n →ₗ[ℂ] Label}
variable {d : ℕ}

def Small (d : ℕ) (f : Test) : Prop :=
  ∀ j ≤ d, SchwartzMap.seminorm ℂ 0 j f ≤ 1

def Admissible {w : Window} (O : Set E4) (d : ℕ) (f : Probe w) : Prop :=
  tsupport f.f ⊆ O ∧ Small d f.f

def BoundedClaim : Prop :=
  ∀ {w : Window} {O : Set E4}, IsOpen O → O.Nonempty → O ⊆ inside w →
    ∀ (d : ℕ) {n : ℕ} {R : Reference} {J : Label.dim n →ₗ[ℂ] Label}, Model R J →
    ∃ (m : ℕ) (P : Fin m → Probe w), m ≤ finrank ℂ (LinearMap.range (R.M.read.comp J)) ∧
      (∀ i, Admissible O d (P i)) ∧ ∀ V,
        SectorMoments.form (SectorMoments.labels n) (referenceForm R J P) V V = 0 ↔
          J V ∈ FieldNodes.null R.G

def BoundedFreeClaim : Prop :=
  ∀ {w : Window} {O : Set E4}, IsOpen O → O.Nonempty → O ⊆ inside w →
    ∀ (d : ℕ) {n : ℕ} {R : Reference} {J : Label.dim n →ₗ[ℂ] Label}, ModelsFree R J →
    ∃ (m : ℕ) (P : Fin m → Probe w), m ≤ finrank ℂ (LinearMap.range (R.M.read.comp J)) ∧
      (∀ i, Admissible O d (P i)) ∧ SectorMoments.Counts n (referenceForm R J P)

#print axioms LocalVacuumTests.Small
#print axioms LocalVacuumTests.Admissible
#print axioms LocalVacuumTests.BoundedClaim
#print axioms LocalVacuumTests.BoundedFreeClaim
end LocalVacuumTests
