import WilsonPatch.SeamFrame
import WilsonPatch.OrbitPrice
import WilsonPatch.TrialScale

/-!
# The pressure comparison remains valid in the magnetic twist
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
open XuGap.ActualU1GaugeContinuityU01 (collar_continuous traceReal_continuous)
variable {n : ℕ} [NeZero n] {δ β : ℝ}

theorem joint_continuous (w : Twist n) (β : ℝ) : Continuous (jointGauge w β) := by
  apply continuous_finset_prod
  intro f _
  have a := fundamental_continuous.comp (route_cont w f)
  unfold smoothed uniformPlane
  split
  · exact (continuous_const.mul (traceReal_continuous.comp a)).rexp.mul (collar_continuous.comp a)
  · exact continuous_const

theorem joint_integrable (w : Twist n) (β : ℝ) : Integrable (jointGauge w β) (linkMeasure n) := by
  letI : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure;infer_instance
  exact (joint_continuous w β).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem joint_nonneg (w : Twist n) (β : ℝ) (A : Config n) : 0 ≤ jointGauge w β A :=
  prod_nonneg fun f _ => joint_pos w β A f

theorem joint_upper (w : Twist n) (c : CollarConstant) (h : 0 ≤ β) :
    (∫ A, jointGauge w β A ∂linkMeasure n) ≤ baseline β n * polarGain β n := by
  simpa only [mul_one] using polar_price w c h (joint_integrable w β) zero_le_one
    (fun _ => by rw [mul_one])

theorem twisted_near (w : Twist n) (A : Config n) (m : A ∈ patch 1 δ) (f : Face n) :
    chord (route w f A) ≤ 4*δ := by
  unfold route
  refine four_chords _ _ _ _ (measurement A m _) ?_ ?_ (measurement A m _)
  · rw [chord_conj]; exact measurement A m _
  · rw [chord_conj]; exact measurement A m _

theorem magnetic_shell (A : Config n) (g : Sites n)
    (m : changeFrame (transitions n) g A ∈ patch 1 δ) (f : Face n) (p : f.2.1 ≠ f.2.2) :
    chord (route (magneticTwist n) f A) ≤ 4*δ := by
  have d := twisted_near (magneticTwist n) _ m f
  rwa [magnetic_frame _ _ f p,chord_conj] at d

theorem magnetic_lower (c : CollarConstant) (h : 0 ≤ β) (n q : ℕ) [NeZero n] (p : 0 < q)
    (t : c.κ * (32/(q:ℝ))^2 ≤ 1) :
    orbitFloor c β n q ≤ ∫ A, jointGauge (magneticTwist n) β A ∂linkMeasure n := by
  refine orbit_mass (transitions n) 1 (joint_integrable _ _) (joint_nonneg _ _)
    (pow_pos (rate_pos _ _ _) _).le q p ?_
  intro A g z
  refine joint_lower _ c h t A ?_
  intro f a
  rw [show 32/(q:ℝ) = 4*(8/(q:ℝ)) by ring]
  exact magnetic_shell A g z f a.ne

#print axioms XuGap.MagneticGrid.WilsonPatch.joint_continuous
#print axioms XuGap.MagneticGrid.WilsonPatch.joint_integrable
#print axioms XuGap.MagneticGrid.WilsonPatch.joint_nonneg
#print axioms XuGap.MagneticGrid.WilsonPatch.joint_upper
#print axioms XuGap.MagneticGrid.WilsonPatch.twisted_near
#print axioms XuGap.MagneticGrid.WilsonPatch.magnetic_shell
#print axioms XuGap.MagneticGrid.WilsonPatch.magnetic_lower

end XuGap.MagneticGrid.WilsonPatch
