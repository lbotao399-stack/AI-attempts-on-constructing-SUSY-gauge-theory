import WilsonPatch.LinkChord
import WilsonPatch.FrameMean

/-!
# Quantitative lower mass for an orbit of nearby configurations
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open MeasureTheory Filter Topology
open scoped Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 Mat2 fundamental traceReal
  cutoffBump collar gaugeHaar linkMeasure plaquetteWeight)
open XuGap.ActualU1GaugeAdmissionU01 (fund_norm_one fundamental_chord_sq fund_inv fund_mul)
open XuGap.ActualU1GaugeContinuityU01 (fundamental_continuous cutoffBump_continuous)
open XuGap.ActualU2GaugeMass (collar_identity_positive)


open Finset
open XuGap.ActualFiniteSU2OverlapU01 (Link)
variable {n : ℕ} [NeZero n] {δ : ℝ}

theorem positive_test (θ V : Config n) (g : Sites n) (A : Config n)
    (p : 0 < δ) (h : 0 < frameTest (tent δ) θ V g A) :
    changeFrame θ g A ∈ patch V (2*δ) := by
  rw [patch_mem]
  intro i
  have e : linkTest (tent δ) θ V g A i ≠ 0 := by
    intro d
    exact h.ne' (prod_eq_zero (mem_univ i) d)
  have t := tent_outside p _ (lt_of_le_of_ne (tent_pos _ _) (Ne.symm e))
  change chord ((V i)⁻¹ * changeFrame θ g A i) < 2*δ at t
  rwa [chord_sub] at t

theorem orbit_mass (θ V : Config n)
    {F : Config n → ℝ} (c : Integrable F (linkMeasure n)) (a : ∀ A, 0 ≤ F A)
    {B : ℝ} (b : 0 ≤ B) (q : ℕ) (p : 0 < q)
    (h : ∀ A g, changeFrame θ g A ∈ patch V (8/(q:ℝ)) → B ≤ F A) :
    B * linkPrice q ^ (3*n^4+1) ≤ ∫ A, F A ∂linkMeasure n := by
  have t : 0 < 4/(q:ℝ) := by positivity
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (link_price_pos q).le (tent_count q p) _) b).trans ?_
  refine box_floor (tent_cont _) (tent_pos _) (tent_max _) (tent_mass_pos t) θ V c a b ?_
  intro A g u
  apply h A g
  rw [show 8/(q:ℝ) = 2*(4/(q:ℝ)) by ring]
  exact positive_test θ V g A t u

#print axioms XuGap.MagneticGrid.WilsonPatch.positive_test
#print axioms XuGap.MagneticGrid.WilsonPatch.orbit_mass

end XuGap.MagneticGrid.WilsonPatch
