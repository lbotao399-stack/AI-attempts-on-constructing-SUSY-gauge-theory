import WilsonPatch.LinkChord

/-!
# Choose a grid at the thermal width without any relation to the period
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

def meshCost (c : CollarConstant) :=
  Real.log 8 + 3*Real.log 99 + 3/2*Real.log (1+c.κ)

theorem mesh_log (c : CollarConstant) (h : 0 ≤ β) (q : ℕ)
    (u : 2*(q:ℝ)+1 ≤ 99*Real.sqrt (1+c.κ+β)) :
    -(meshCost c + 3/2*Real.log (1+β)) ≤ Real.log (linkPrice q) := by
  have p := c.pos
  have b : 1+c.κ+β ≤ (1+c.κ)*(1+β) := by nlinarith [mul_nonneg p.le h]
  have a := Real.log_le_log (by positivity) u
  have d := Real.log_le_log (by positivity) b
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_sqrt (by positivity)] at a
  rw [Real.log_mul (by positivity) (by positivity)] at d
  rw [linkPrice,Real.log_inv,Real.log_mul (by norm_num) (by positivity),Real.log_pow,meshCost]
  norm_num
  linarith only [a,d]

theorem grid_scale (c : CollarConstant) (h : 0 ≤ β) :
    ∃ q : ℕ, 0 < q ∧ c.κ * (32/(q:ℝ))^2 ≤ 1 ∧
      (c.κ + β/2) * (32/(q:ℝ))^2 ≤ 1 ∧
      -(meshCost c + 3/2*Real.log (1+β)) ≤ Real.log (linkPrice q) := by
  have p := c.pos
  let a := Real.sqrt (1+c.κ+β)
  have d : a^2 = 1+c.κ+β := Real.sq_sqrt (by positivity)
  have b : 1 ≤ a := by nlinarith [Real.sqrt_nonneg (1+c.κ+β)]
  let q := ⌈32*a⌉₊
  have f : 32*a ≤ (q:ℝ) := Nat.le_ceil _
  have g : (q:ℝ) < 32*a+1 := Nat.ceil_lt_add_one (by linarith)
  have e : 0 < (q:ℝ) := by linarith
  have t : (c.κ + β/2) * (32/(q:ℝ))^2 ≤ 1 := by
    rw [div_pow,←mul_div_assoc,div_le_one (by positivity)]
    nlinarith [pow_le_pow_left₀ (by linarith) f 2]
  exact ⟨q,Nat.cast_pos.mp e,(mul_le_mul_of_nonneg_right
    (show c.κ ≤ c.κ+β/2 by linarith) (sq_nonneg _)).trans t,t,
    mesh_log c h q (by change _ ≤ 99*a; linarith)⟩

theorem mean_pos (β : ℝ) : 0 < meanHeat β :=
  integral_pos_of_integrable_nonneg_nonzero (heat_cont β) (on_group (heat_cont β))
    (fun _ => (Real.exp_pos _).le) (show heat β 1 ≠ 0 from (Real.exp_pos _).ne')

theorem polar_pos (β : ℝ) (n : ℕ) : 0 < polarGain β n := pow_pos (mean_pos _) _

theorem polar_log (h : 0 ≤ β) :
    Real.log (meanHeat β) ≤ Real.log 27 / 2 - 3/2 * Real.log (1+β) := by
  have p := mean_pos β
  have a := Real.log_le_log (by positivity) (haar_upper h)
  have b := Real.log_le_log (show 0 < 1+β by positivity) (show 1+β ≤ 2*β+3 by linarith)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at a
  norm_num at a
  linarith only [a,b]

#print axioms XuGap.MagneticGrid.WilsonPatch.meshCost
#print axioms XuGap.MagneticGrid.WilsonPatch.mesh_log
#print axioms XuGap.MagneticGrid.WilsonPatch.grid_scale
#print axioms XuGap.MagneticGrid.WilsonPatch.mean_pos
#print axioms XuGap.MagneticGrid.WilsonPatch.polar_pos
#print axioms XuGap.MagneticGrid.WilsonPatch.polar_log

end XuGap.MagneticGrid.WilsonPatch
