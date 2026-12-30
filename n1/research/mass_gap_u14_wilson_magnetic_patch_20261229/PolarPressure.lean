import WilsonPatch.AxialGauge

/-!
# The integrated upper bound on the actual untwisted and auxiliary twisted actions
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
open XuGap.ActualFiniteSU2OverlapU01 (advance plaquette gaugeDensity)
open XuGap.ActualU1GaugeContinuityU01 (gaugeDensity_continuous collar_continuous traceReal_continuous)
variable {n : ℕ} [NeZero n] {β : ℝ}

theorem skeleton_integrable (w : Twist n) (β : ℝ) : Integrable (skeleton w β) (linkMeasure n) := by
  letI : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure;infer_instance
  have a : Continuous (skeleton w β) :=
    test_cont w (φ:=fun _ => heat β) (fun _ => heat_cont β) (pivots n)
  exact a.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem skeleton_mean (w : Twist n) (β : ℝ) :
    (∫ A, skeleton w β A ∂linkMeasure n) = polarGain β n :=
  full_product w (heat_cont β)

theorem polar_price (w : Twist n) (c : CollarConstant) (h : 0 ≤ β) {r : ℝ}
    {F : Config n → ℝ} (hf : Integrable F (linkMeasure n)) (a : 0 ≤ r)
    (b : ∀ A, F A ≤ jointGauge w β A * r) :
    (∫ A, F A ∂linkMeasure n) ≤ baseline β n * polarGain β n * r := by
  have t (A) : F A ≤ baseline β n * skeleton w β A * r :=
    (b A).trans (mul_le_mul_of_nonneg_right (factor_gauge w c h A) a)
  have g := integral_mono hf (((skeleton_integrable w β).const_mul (baseline β n)).mul_const r) t
  rw [integral_mul_const,integral_const_mul,skeleton_mean] at g
  exact g

theorem unseamed (β : ℝ) (A : Config n) :
    jointGauge (fun _ => (1,1)) β A = gaugeDensity β A := by
  have a (x : Site n) (i j : Fin 4) :
      fundamental (route (fun _ => (1,1)) (x,i,j) A) = plaquette A x i j := by
    simp only [route,east,north,west,south,one_mul,inv_one,mul_one,plaquette,fund_mul,fund_inv]
  unfold jointGauge
  rw [Fintype.prod_prod_type]
  simp_rw [Fintype.prod_prod_type (α₁:=Fin 4) (α₂:=Fin 4)]
  simp only [smoothed,uniformPlane,a,gaugeDensity]

theorem physical_price (c : CollarConstant) (h : 0 ≤ β) (n : ℕ) [NeZero n] :
    (∫ A, gaugeDensity β A ∂linkMeasure n) ≤ baseline β n * polarGain β n := by
  letI : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure;infer_instance
  have t : Integrable (gaugeDensity β) (linkMeasure n) :=
    (gaugeDensity_continuous _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simpa only [mul_one] using polar_price (fun _ => (1,1)) c h t zero_le_one
    (fun A => by rw [unseamed,mul_one])

#print axioms XuGap.MagneticGrid.WilsonPatch.skeleton_integrable
#print axioms XuGap.MagneticGrid.WilsonPatch.skeleton_mean
#print axioms XuGap.MagneticGrid.WilsonPatch.polar_price
#print axioms XuGap.MagneticGrid.WilsonPatch.unseamed
#print axioms XuGap.MagneticGrid.WilsonPatch.physical_price

end XuGap.MagneticGrid.WilsonPatch
