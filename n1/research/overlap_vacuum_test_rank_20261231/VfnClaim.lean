import VfvClaim

/-!
# Exact null space of the smooth diagonals for a centered reference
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

variable {x y : E4}
open Recon PointProfiles
variable {κ : ℝ → Test}
variable {A : ∀ k, (Fin k → M.T.L) → (Fin k → Fin 4 → ℂ) → M.T.U.smooth}

def RecognizeClaim : Prop :=
  ∀ {S : Schwinger} {G : Points} {o : Ops} {M : Mixture},
    PointClauses S G o → TranslationClause G → RotationClauses G o →
    ReflectionClauses S G o → Built S G o M → VacuumUnique M.T →
    ∀ {V : Label}, Centered G V → (Invisible S o V ↔ V ∈ FieldNodes.null G)

#print axioms VacuumTestsFree.RecognizeClaim
end VacuumTestsFree
