import LrfClaim
import LatticeDag.Split.Separate

/-!
# An ordered Euclidean two-point test for a null label
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace VacuumTestsFree

open SmoothProfiles LevelReadings
open Function
open LatticeDag.Split
variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}
variable {U V : Label} {m n : ℕ} {w : Window}

def First (G : Points) (V : Label) : Prop :=
  ∀ (W : Label) (x : Fin 2 → E4), x 0 0 < x 1 0 → G 2 x ![V,W] = 0

def FirstClaim : Prop :=
  ∀ {S : Schwinger} {G : Points} {o : Ops} {M : Mixture},
    PointClauses S G o → RotationClauses G o → Built S G o M →
    ∀ {V : Label}, First G V → V ∈ FieldNodes.null G

#print axioms VacuumTestsFree.First
#print axioms VacuumTestsFree.FirstClaim
end VacuumTestsFree
