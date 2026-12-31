import PegClaim
import PstClaim

/-!
# Two and four point readings entirely in the original Euclidean table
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
variable {m p : ℕ} {r d : ℝ}

def pairLabels (o : Ops) (W V : Label) : Fin 2 → Label := ![o.star W,V]

def two (G : Points) (o : Ops) (P : Probes m p) (r : ℝ) (W V : Label) : ℂ :=
  ∑ j, ∑ i, ∑ l, weight r P j i l *
    G 2 (joined (first r (P.site j i)) (first r (P.site j l))) (pairLabels o W V)

def squareTable (G : Points) (o : Ops) (P : Probes m p) (r d : ℝ) (W V : Label) : ℂ :=
  ∑ j, ∑ i, ∑ l, ∑ k, ∑ a, ∑ b,
    conj (weight r P j i l) * (weight r P k a b *
      G 4 (joined (second r d (P.site j i) (P.site j l))
                  (second r d (P.site k a) (P.site k b)))
        (labels o (pairLabels o W V) (pairLabels o W V)))

def TransferClaim : Prop :=
  ∀ {M : Mixture} {S : Schwinger} {G : Points} {o : Ops}, Built S G o M →
    ∀ {m p} (P : Probes m p), ∃ (g : Fin m → Test) (h : ℝ → Fin m → Test),
      (∀ r > 0, ∀ j x, h r j (r • x) = g j x) ∧
      (∀ r > 0, ∀ j, ∫ x, h r j x = 0) ∧
      ∀ r > 0, ∀ W V : Label,
        SectorMoments.gram (whole M.T) (h r) (M.read W) (M.read V) = two G o P r W V ∧
        ∀ d > 0, ∀ ε : ℝ,
          (squareTable G o P r d W V).re - ‖two G o P r W V‖ ^ 2 < ε →
          ∃ f, SectorMoments.UnitMass f ∧
            SectorMoments.varianceBound M.T (h r) (M.read W) (M.read V) f < ε

#print axioms PointProfiles.pairLabels
#print axioms PointProfiles.two
#print axioms PointProfiles.squareTable
#print axioms PointProfiles.TransferClaim
end PointProfiles
