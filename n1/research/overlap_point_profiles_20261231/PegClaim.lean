import PmvClaim

/-!
# Read arbitrary positive Euclidean words in a built mixture
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace PointProfiles

open Recon
variable {M : Mixture} {S : Schwinger} {G : Points} {o : Ops}
variable {κ : ℝ → Test}
variable {A : ∀ k, (Fin k → M.T.L) → (Fin k → Fin 4 → ℂ) → M.T.U.smooth}

def joined {k m : ℕ} (x : Fin k → E4) (y : Fin m → E4) : Fin (k+m) → E4 :=
  Fin.append (fun j => FieldNodes.flip (x j.rev)) y

def labels (o : Ops) {k m : ℕ} (V : Fin k → Label) (W : Fin m → Label) :
    Fin (k+m) → Label :=
  Fin.append (fun j => o.star (V j.rev)) W

def JointClaim : Prop :=
  ∀ {M : Mixture} {S : Schwinger} {G : Points} {o : Ops} {κ : ℝ → Test}
    {A : ∀ k, (Fin k → M.T.L) → (Fin k → Fin 4 → ℂ) → M.T.U.smooth},
    Built S G o M → IsHeat κ → PointField M.T κ A →
    ∀ {k m : ℕ} (V : Fin k → Label) (W : Fin m → Label) (x : Fin k → E4) (y : Fin m → E4),
      euclid x ∈ tubeP k → euclid y ∈ tubeP m →
      ⟪(A k (M.read ∘ V) (euclid x) : M.T.H),(A m (M.read ∘ W) (euclid y) : M.T.H)⟫_ℂ =
        G (k+m) (joined x y) (labels o V W)

#print axioms PointProfiles.joined
#print axioms PointProfiles.labels
#print axioms PointProfiles.JointClaim
end PointProfiles
