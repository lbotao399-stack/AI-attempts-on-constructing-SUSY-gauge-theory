import SkrClaim
import PtwoClaim

/-!
# Separated Euclidean readings at two and four arguments
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace SmoothProfiles

open Recon PointProfiles
variable {κ : ℝ → Test} {r d : ℝ} {m : ℕ}
variable {w : Window}

def lone (r : ℝ) (x : E4) : Fin 1 → E4 := fun _ => r • x

def pairAt (r d : ℝ) (x y : E4) : Fin 2 → E4 :=
  ![r • (FieldNodes.flip x + d • e0), r • (y + d • e0)]

def factor (r : ℝ) : ℂ := conj ((r ^ 4 : ℝ) : ℂ) * ((r ^ 4 : ℝ) : ℂ)

def duo (G : Points) (o : Ops) (P : Fin m → Probe w) (r : ℝ) (W V : Label) : ℂ :=
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  ∑ j, ∫ x, conj ((P j).f x) * ∫ y, (P j).f y *
    (factor r * G 2 (joined (lone r x) (lone r y)) (pairLabels o W V))

def quartet (G : Points) (o : Ops) (P : Fin m → Probe w) (r d : ℝ) (W V : Label) : ℂ :=
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  ∑ j, ∑ k,
    ∫ x, (P j).f x * ∫ y, conj ((P j).f y) *
    ∫ u, conj ((P k).f u) * ∫ v, (P k).f v *
      (conj (factor r) * (factor r *
        G 4 (joined (pairAt r d x y) (pairAt r d u v))
          (PointProfiles.labels o (pairLabels o W V) (pairLabels o W V))))

def TransferClaim : Prop :=
  ∀ {M : Mixture} {S : Schwinger} {G : Points} {o : Ops}, Built S G o M →
    ∀ {m w} (P : Fin m → Probe w), ∃ (g : Fin m → Test) (h : ℝ → Fin m → Test),
      (∀ r > 0, ∀ j x, h r j (r • x) = g j x) ∧
      (∀ r > 0, ∀ j, ∫ x, h r j x = 0) ∧
      ∀ r > 0, ∀ W V : Label,
        SectorMoments.gram (whole M.T) (h r) (M.read W) (M.read V) = duo G o P r W V ∧
        ∀ d > w.hi, ∀ ε : ℝ,
          (quartet G o P r d W V).re - ‖duo G o P r W V‖ ^ 2 < ε →
          ∃ f, SectorMoments.UnitMass f ∧
            SectorMoments.varianceBound M.T (h r) (M.read W) (M.read V) f < ε

#print axioms SmoothProfiles.lone
#print axioms SmoothProfiles.pairAt
#print axioms SmoothProfiles.factor
#print axioms SmoothProfiles.duo
#print axioms SmoothProfiles.quartet
#print axioms SmoothProfiles.TransferClaim
end SmoothProfiles
