import WilsonPatch.TailRatio
import WilsonPatch.PressureShift

/-!
# Exponential suppression on both sides of the thermal scale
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


variable {β : ℝ} {n : ℕ} [NeZero n]

theorem high_share (c : CollarConstant) (h : 0 ≤ β)
    (a : Real.log (1+β) ≤ (n:ℝ)^4) :
    probability β {A : Config n | hot c * (n:ℝ)^4 ≤ β * energy A} ≤
      Real.exp (-(n:ℝ)^4) := by
  refine (tilt_share h (show 0 ≤ β/2 by positivity) ?_ ?_).trans
    (Real.exp_le_exp.mpr (heat_shift c h a))
  · exact (isClosed_le continuous_const
      (continuous_const.mul (energy_cont (fun _ => (1,1))))).measurableSet
  · intro A t
    change hot c * (n:ℝ)^4 ≤ β * energy A at t
    linarith only [t]

theorem low_share (c : CollarConstant) (h : 1 ≤ β) (p : 2 ≤ n)
    (a : Real.log (1+β) ≤ (n:ℝ)^4) :
    probability β {A : Config n | β * energy A ≤ cool c * (n:ℝ)^4} ≤
      Real.exp (-(n:ℝ)^4) := by
  have g : 0 ≤ β := by linarith
  have r : 0 < 2*Real.exp (cost c+1) := by positivity
  refine (tilt_share g (mul_nonneg r.le g) ?_ ?_).trans
    (Real.exp_le_exp.mpr (cold_shift c h p a))
  · exact (isClosed_le (continuous_const.mul (energy_cont (fun _ => (1,1))))
      continuous_const).measurableSet
  · intro A t
    change β * energy A ≤ cool c * (n:ℝ)^4 at t
    have d := mul_le_mul_of_nonneg_left t r.le
    rw [cool,mul_inv_cancel_left₀ r.ne'] at d
    have e : 0 ≤ β * energy A := mul_nonneg g (energy_pos _ _)
    linarith only [d,e]

theorem thermal_interval :
    ∃ b B : ℝ, 0 < b ∧ b < B ∧
      ∀ β : ℝ, 1 ≤ β → ∀ n : ℕ, ∀ [NeZero n], 2 ≤ n → Real.log (1+β) ≤ (n:ℝ)^4 →
        probability β {A : Config n | β * energy A ≤ b * (n:ℝ)^4} +
          probability β {A : Config n | B * (n:ℝ)^4 ≤ β * energy A} ≤
          2 * Real.exp (-(n:ℝ)^4) := by
  obtain ⟨c⟩ := constant_exists
  obtain ⟨r,s,t⟩ := scales c
  refine ⟨_,_,r,s.trans t,?_⟩
  intro β h n _ p a
  rw [two_mul]
  exact add_le_add (low_share c h p a) (high_share c (zero_le_one.trans h) a)

#print axioms XuGap.MagneticGrid.WilsonPatch.high_share
#print axioms XuGap.MagneticGrid.WilsonPatch.low_share
#print axioms XuGap.MagneticGrid.WilsonPatch.thermal_interval

end XuGap.MagneticGrid.WilsonPatch
