import VfpClaim

/-!
# Single smooth diagonal readings and the one-point vacuum vector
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

def Invisible (S : Schwinger) (o : Ops) (V : Label) : Prop :=
  ∀ {w : Window} (f : Probe w), S 2 (pairLabels o V V) (twice 1 f) = 0

def Centered (G : Points) (V : Label) : Prop :=
  ∀ x : Fin 1 → E4, G 1 x (fun _ => V) = 0

def atOne {M : Mixture}
    (A : ∀ k, (Fin k → M.T.L) → (Fin k → Fin 4 → ℂ) → M.T.U.smooth)
    (V : Label) (x : E4) : M.T.H :=
  A 1 (M.read ∘ fun _ => V) (euclid (fun _ => x))

def OneClaim : Prop :=
  ∀ {M : Mixture} {S : Schwinger} {G : Points} {o : Ops} {κ : ℝ → Test}
    {A : ∀ k, (Fin k → M.T.L) → (Fin k → Fin 4 → ℂ) → M.T.U.smooth},
    PointClauses S G o → Built S G o M → VacuumUnique M.T → Kernels κ →
    PointField M.T κ A → ∀ {V : Label}, Centered G V → Invisible S o V →
    ∀ x : E4, 0 < x 0 → atOne (M := M) A V x = 0

#print axioms VacuumTestsFree.Invisible
#print axioms VacuumTestsFree.Centered
#print axioms VacuumTestsFree.atOne
#print axioms VacuumTestsFree.OneClaim
end VacuumTestsFree
