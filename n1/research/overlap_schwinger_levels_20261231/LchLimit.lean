import LchFlow
import SsmEnd

/-!
# Transport the real-time heat limit back to the Schwinger functional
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

theorem shifted_time (hr : 0 < r) (d : ℝ) :
    Tendsto (fun t : ℝ => r * (t-d)) atTop atTop := by
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [eventually_ge_atTop (d+a/r)] with t ht
  exact (div_le_iff₀' hr).mp (by linarith)

theorem four_norm (pt : PointClauses S G o) (b : Built S G o M)
    (hk : IsHeat κ) (a : PointField M.T κ A) (hr : 0 < r)
    (hd : w.hi < d) (P : Fin m → Probe w) (W V : Label) :
    (fourTest S o P r d W V).re = ‖packets A P r d (M.read W) (M.read V)‖ ^ 2 := by
  rw [four_reading pt hr hd,quartet_norm b hk a hr hd]

theorem shifted_limit (pt : PointClauses S G o) (b : Built S G o M) (hk : IsHeat κ)
    (a : PointField M.T κ A) (hr : 0 < r) (hd : w.hi < d) (P : Fin m → Probe w) (W V : Label)
    {L : ℝ} (h : Tendsto (fun t => ‖Band.smear M.T.U (κ t)
      (packets A P r d (M.read W) (M.read V))‖ ^ 2) atTop (𝓝 L)) :
    Tendsto (fun t => (fourTest S o P r t W V).re) atTop (𝓝 L) := by
  refine (h.comp (shifted_time hr d)).congr' ?_
  filter_upwards [eventually_gt_atTop d] with t ht
  simp only [Function.comp_apply,packets_heat (PointProfiles.core b.fields b.relativity.spectrum)
    hk a hr hd (sub_pos.mpr ht),show d + (t-d) = t by ring,four_norm pt b hk a hr (hd.trans ht)]

#print axioms LevelReadings.shifted_time
#print axioms LevelReadings.four_norm
#print axioms LevelReadings.shifted_limit
end LevelReadings
