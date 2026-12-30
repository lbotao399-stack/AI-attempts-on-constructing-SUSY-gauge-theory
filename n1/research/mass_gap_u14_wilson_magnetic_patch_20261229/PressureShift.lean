import WilsonPatch.Pressure

/-!
# Coupling comparisons at fixed volume, including the twelve unmatched powers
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


variable {β γ : ℝ} {n : ℕ} [NeZero n]

def cost (c : CollarConstant) := 12+4*meshCost c+3*(Real.log 27/2)

theorem mesh_nonneg (c : CollarConstant) : 0 ≤ meshCost c := by
  have a := Real.log_nonneg (show (1:ℝ) ≤ 8 by norm_num)
  have b := Real.log_nonneg (show (1:ℝ) ≤ 99 by norm_num)
  have d := Real.log_nonneg (show (1:ℝ) ≤ 1+c.κ from le_add_of_nonneg_right c.pos.le)
  unfold meshCost
  linarith

theorem cost_pos (c : CollarConstant) : 0 < cost c := by
  have a := Real.log_nonneg (show (1:ℝ) ≤ 27 by norm_num)
  unfold cost
  linarith [mesh_nonneg c]

theorem volume_one (n : ℕ) [NeZero n] : 1 ≤ (n:ℝ)^4 := by
  exact_mod_cast (show 1 ≤ n^4 from Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (NeZero.ne n)))

theorem pressure_shift (c : CollarConstant) (h : 0 ≤ β) (q : 0 ≤ γ)
    (a : Real.log (1+β) ≤ (n:ℝ)^4) :
    pressure β n - pressure γ n ≤ cost c * (n:ℝ)^4 +
      (3*(n:ℝ)^4-3)*(3/2)*(Real.log (1+β) - Real.log (1+γ)) := by
  have v := volume_one n
  have f := mul_nonneg (sub_nonneg.mpr v) (mesh_nonneg c)
  unfold cost
  linarith only [log_pressure_upper c h n,log_pressure_lower q n,a,f,
    Real.log_nonneg (show (1:ℝ) ≤ 27 by norm_num)]

def hot (c : CollarConstant) := 2*(cost c+9/2*Real.log 2+1)
def cool (c : CollarConstant) := (2*Real.exp (cost c+1))⁻¹

theorem scales (c : CollarConstant) : 0 < cool c ∧ cool c < 1 ∧ 1 < hot c := by
  have b := cost_pos c
  have d : 1 < Real.exp (cost c+1) := Real.one_lt_exp_iff.mpr (by linarith)
  refine ⟨inv_pos.mpr (by positivity),inv_lt_one_of_one_lt₀ (by linarith),?_⟩
  unfold hot
  linarith [Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)]

theorem heat_shift (c : CollarConstant) (h : 0 ≤ β)
    (a : Real.log (1+β) ≤ (n:ℝ)^4) :
    -(hot c * (n:ℝ)^4)/2 + pressure β n - pressure (β/2) n ≤ -(n:ℝ)^4 := by
  have x := Real.log_le_log (show 0 < 1+β by positivity)
    (show 1+β ≤ 2*(1+β/2) by linarith)
  rw [Real.log_mul (by norm_num) (by positivity)] at x
  have y := mul_le_mul_of_nonneg_left x (show 0 ≤ 3*(n:ℝ)^4-3 by linarith [volume_one n])
  unfold hot
  linarith only [pressure_shift c h (show 0 ≤ β/2 by positivity)
    a,y,Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)]

theorem cold_shift (c : CollarConstant) (h : 1 ≤ β) (p : 2 ≤ n)
    (a : Real.log (1+β) ≤ (n:ℝ)^4) :
    (n:ℝ)^4 + pressure β n - pressure (2*Real.exp (cost c+1)*β) n ≤ -(n:ℝ)^4 := by
  have f : 0 ≤ β := by linarith
  have u := Real.exp_pos (cost c+1)
  have x := Real.log_le_log (show 0 < Real.exp (cost c+1)*(1+β) by positivity)
    (show Real.exp (cost c+1)*(1+β) ≤ 1+2*Real.exp (cost c+1)*β by
      nlinarith [mul_le_mul_of_nonneg_left h u.le])
  rw [Real.log_mul u.ne' (by positivity),Real.log_exp] at x
  have z : (2:ℝ)^4 ≤ (n:ℝ)^4 :=
    pow_le_pow_left₀ (by norm_num) (by exact_mod_cast p) _
  have y := mul_le_mul_of_nonneg_left x (show 0 ≤ 3*(n:ℝ)^4-3 by linarith [volume_one n])
  have e := mul_nonneg (show 0 ≤ 3*(n:ℝ)^4-3-2*(n:ℝ)^4 by linarith)
    (show 0 ≤ cost c+1 by linarith [cost_pos c])
  linarith only [pressure_shift c f
    (show 0 ≤ 2*Real.exp (cost c+1)*β by positivity) a,y,e,z,
    mul_nonneg (cost_pos c).le (show 0 ≤ (n:ℝ)^4 by positivity)]

#print axioms XuGap.MagneticGrid.WilsonPatch.cost
#print axioms XuGap.MagneticGrid.WilsonPatch.mesh_nonneg
#print axioms XuGap.MagneticGrid.WilsonPatch.cost_pos
#print axioms XuGap.MagneticGrid.WilsonPatch.volume_one
#print axioms XuGap.MagneticGrid.WilsonPatch.pressure_shift
#print axioms XuGap.MagneticGrid.WilsonPatch.hot
#print axioms XuGap.MagneticGrid.WilsonPatch.cool
#print axioms XuGap.MagneticGrid.WilsonPatch.scales
#print axioms XuGap.MagneticGrid.WilsonPatch.heat_shift
#print axioms XuGap.MagneticGrid.WilsonPatch.cold_shift

end XuGap.MagneticGrid.WilsonPatch
