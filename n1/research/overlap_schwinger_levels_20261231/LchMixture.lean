import LchCluster
import TexEnd

/-!
# The receiver in a mixture retains the entire invariant subspace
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
variable {A : ∀ k, (Fin k → M.T.L) → (Fin k → Fin 4 → ℂ) → M.T.U.smooth}

open SectorMoments (productVector gram)
open HeatLimit (spread)

theorem centered_eq (pt : PointClauses S G o) (b : Built S G o M)
    (hk : IsHeat κ) (a : PointField M.T κ A) {P : Fin m → Probe w} {g : Fin m → Test}
    (h : ∀ j, Lift κ (P j) (g j)) (hr : 0 < r) (hd : w.hi < d) (W V : Label)
    {D : Decomposition M.T} (c : Decomposes D) :
    spread D (lifted g r) (M.read W) (M.read V) =
      ‖(proj M.T (packets A P r d (M.read W) (M.read V)) : M.T.H)‖ ^ 2 -
        ‖twoTest S o P r W V‖ ^ 2 := by
  let y := productVector (whole M.T) (lifted g r) (M.read W) (M.read V)
  have e : HeatLimit.Projects M.T.U y (proj M.T y : M.T.H) :=
    ⟨fixed_proj y,fun _ p => test_proj p y⟩
  unfold spread
  rw [HeatLimit.variance_identity b.fields b.relativity.spectrum c _ _ _ e]
  unfold y
  rw [fixed_packets b.fields b.relativity.spectrum hk a h hr hd,gram_exact b hk a h hr,
    two_reading pt hr]

theorem excess_limit (pt : PointClauses S G o) (b : Built S G o M)
    (hk : IsHeat κ) (a : PointField M.T κ A) {P : Fin m → Probe w} {g : Fin m → Test}
    (h : ∀ j, Lift κ (P j) (g j)) (hr : 0 < r) (W V : Label)
    {D : Decomposition M.T} (c : Decomposes D) :
    Tendsto (Excess S o P r W V) atTop (𝓝 (spread D (lifted g r) (M.read W) (M.read V))) := by
  have hd : w.hi < w.hi + 1 := lt_add_one _
  rw [centered_eq pt b hk a h hr hd _ _ c]
  have t := (HeatLimit.mixed b.relativity.spectrum hk
    (packets A P r (w.hi+1) (M.read W) (M.read V))).norm.pow 2
  exact (shifted_limit pt b hk a hr hd P W V t).sub_const _

#print axioms LevelReadings.centered_eq
#print axioms LevelReadings.excess_limit
end LevelReadings
