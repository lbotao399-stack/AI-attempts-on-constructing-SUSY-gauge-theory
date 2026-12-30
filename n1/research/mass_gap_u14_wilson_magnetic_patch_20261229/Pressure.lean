import WilsonPatch.TrialScale
import WilsonPatch.OrbitPrice

/-!
# Finite pressure bounds with all powers of period and coupling retained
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


variable {β : ℝ}

def pressure (β : ℝ) (n : ℕ) [NeZero n] :=
  -Real.log (gaugeMass β n / baseline β n)

theorem mass_pos (h : 0 ≤ β) (n : ℕ) [NeZero n] : 0 < gaugeMass β n := by
  obtain ⟨c⟩ := constant_exists
  obtain ⟨q,p,t,_,_⟩ := grid_scale c h
  exact lt_of_lt_of_le (orbit_pos _ _ _ _) (physical_lower c h n q p t)

theorem log_pressure_lower (h : 0 ≤ β) (n : ℕ) [NeZero n] :
    (3*(n:ℝ)^4-3) * (3/2 * Real.log (1+β) - Real.log 27 / 2) ≤ pressure β n := by
  obtain ⟨c⟩ := constant_exists
  have b := baseline_pos β n
  have u : gaugeMass β n / baseline β n ≤ polarGain β n :=
    (div_le_iff₀ b).mpr ((physical_price c h n).trans_eq (mul_comm _ _))
  have d := Real.log_le_log (div_pos (mass_pos h n) b) u
  have a : 3 ≤ 3*n^4 := by have := NeZero.pos n; nlinarith [show 0 < n^4 by positivity]
  rw [polarGain,Real.log_pow,Nat.cast_sub a,Nat.cast_mul,Nat.cast_pow] at d
  norm_num at d
  have t : (0:ℝ) ≤ 3*n^4-3 := sub_nonneg.mpr (by exact_mod_cast a)
  unfold pressure
  linarith only [d,mul_le_mul_of_nonneg_left (polar_log h) t]

theorem floor_log (c : CollarConstant) (β : ℝ) (n q : ℕ) :
    Real.log (orbitFloor c β n q / baseline β n) =
      -(6*(n:ℝ)^4)*((c.κ+β/2)*(32/(q:ℝ))^2) +
        (3*(n:ℝ)^4+1)*Real.log (linkPrice q) := by
  rw [Real.log_div (orbit_pos _ _ _ _).ne' (baseline_pos _ _).ne',orbitFloor,
    Real.log_mul (pow_pos (rate_pos _ _ _) _).ne' (pow_pos (link_price_pos _) _).ne',
    Real.log_pow,Real.log_pow,baseline,Real.log_pow,rate,
    Real.log_mul (level_pos _).ne' (Real.exp_pos _).ne',Real.log_exp]
  push_cast
  ring

theorem log_pressure_upper (c : CollarConstant) (h : 0 ≤ β) (n : ℕ) [NeZero n] :
    pressure β n ≤ 6*(n:ℝ)^4 + (3*(n:ℝ)^4+1)*(meshCost c+3/2*Real.log (1+β)) := by
  obtain ⟨q,p,t,u,v⟩ := grid_scale c h
  have b := baseline_pos β n
  have d := Real.log_le_log (div_pos (orbit_pos c β n q) b)
    (div_le_div_of_nonneg_right (physical_lower c h n q p t) b.le)
  rw [floor_log] at d
  unfold pressure
  linarith only [d,mul_le_mul_of_nonneg_left u (show 0 ≤ 6*(n:ℝ)^4 by positivity),
    mul_le_mul_of_nonneg_left v (show 0 ≤ 3*(n:ℝ)^4+1 by positivity)]

#print axioms XuGap.MagneticGrid.WilsonPatch.pressure
#print axioms XuGap.MagneticGrid.WilsonPatch.mass_pos
#print axioms XuGap.MagneticGrid.WilsonPatch.log_pressure_lower
#print axioms XuGap.MagneticGrid.WilsonPatch.floor_log
#print axioms XuGap.MagneticGrid.WilsonPatch.log_pressure_upper

end XuGap.MagneticGrid.WilsonPatch
