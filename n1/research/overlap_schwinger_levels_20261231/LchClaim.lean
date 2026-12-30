import SsmClaim
import TcrClaim

/-!
# Large Euclidean separation in a reference vacuum and in a mixture
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace LevelReadings

open SmoothProfiles
open scoped BigOperators
open Function
variable {r d : ℝ} {w : Window} {m n k : ℕ}
variable {S : Schwinger} {G : Points} {o : Ops}
open Recon
variable {M : Mixture} {κ : ℝ → Test} {s : ℝ}

def ClusterClaim : Prop :=
  ∀ {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}, PointClauses S G o → Built S G o M →
    VacuumUnique M.T → ∀ {m : ℕ} {w : Window} (P : Fin m → Probe w) {r : ℝ}, 0 < r →
    ∀ W V : Label, Tendsto (fun d => (fourTest S o P r d W V).re) atTop
      (𝓝 (‖twoTest S o P r W V‖ ^ 2))

def Excess (S : Schwinger) (o : Ops) (P : Fin m → Probe w) (r : ℝ)
    (W V : Label) (d : ℝ) : ℝ :=
  (fourTest S o P r d W V).re - ‖twoTest S o P r W V‖ ^ 2

def MixtureClaim : Prop :=
  ∀ {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}, PointClauses S G o → Built S G o M →
    ∀ {m : ℕ} {w : Window} (P : Fin m → Probe w),
      ∃ (g : Fin m → Test) (h : ℝ → Fin m → Test),
        (∀ r > 0, ∀ j x, h r j (r • x) = g j x) ∧ (∀ r > 0, ∀ j, ∫ x, h r j x = 0) ∧
        ∀ r > 0, ∀ W V : Label,
          SectorMoments.gram (whole M.T) (h r) (M.read W) (M.read V) = twoTest S o P r W V ∧
          ∀ {D : Decomposition M.T}, Decomposes D →
          let b := HeatLimit.spread D (h r) (M.read W) (M.read V)
          Tendsto (Excess S o P r W V) atTop (𝓝 b) ∧
            IsGLB (Excess S o P r W V '' Set.Ioi w.hi) b

#print axioms LevelReadings.ClusterClaim
#print axioms LevelReadings.Excess
#print axioms LevelReadings.MixtureClaim
end LevelReadings
