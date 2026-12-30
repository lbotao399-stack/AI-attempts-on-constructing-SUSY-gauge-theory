import WilsonPatch.SourceTail

/-!
# Changing an unconditioned quotient when both discarded contributions are small
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 (Config Site Link linkMeasure)
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
variable {S : MagneticScales}
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {b : Micro S} {n M : ℕ} [NeZero n] {p : PatchChoice} {K D B β r t : ℝ}
open Real (exp log)



theorem small_factor (n : ℕ) [NeZero n] : exp (-(n:ℝ)^4) ≤ 1/2 := by
  have r := Real.add_one_le_exp ((n:ℝ)^4)
  rw [Real.exp_neg,←one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith only [r,volume_one n])

theorem ratio_change {d Z q u : ℝ} (z : 0 < Z) (v : 0 ≤ d)
    (j : d ≤ u*Z) (k : u ≤ 1/2) (i : 0 ≤ u) (l : 0 ≤ q)
    {x y : ℂ} (t : ‖x‖ ≤ u*(Z*q)) :
    ‖y / ((Z-d:ℝ):ℂ) - (x+y) / (Z:ℂ)‖ ≤
      2*u*(q + ‖(x+y)/(Z:ℂ)‖) := by
  have h : Z/2 ≤ Z-d := by linarith only [j,mul_le_mul_of_nonneg_right k z.le]
  have p := (half_pos z).trans_le h
  let a := (x+y)/(Z:ℂ)
  have y₀ : (Z:ℂ)*a = x+y := mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr z.ne')
  have e : ((Z-d:ℝ):ℂ) * (y/((Z-d:ℝ):ℂ) - a) = (d:ℂ)*a - x := by
    rw [mul_sub,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr p.ne'),Complex.ofReal_sub,
      sub_mul,y₀]
    ring
  have g := norm_sub_le ((d:ℂ)*a) x
  rw [←e,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos p,abs_of_nonneg v] at g
  apply le_of_mul_le_mul_left _ p
  refine g.trans ((add_le_add (mul_le_mul_of_nonneg_right j (norm_nonneg a)) t).trans ?_)
  change _ ≤ (Z-d) * (2*u*(q+‖a‖))
  exact le_trans (show u*Z*‖a‖ + u*(Z*q) ≤ Z/2 * (2*u*(q+‖a‖)) by apply le_of_eq;ring)
    (mul_le_mul_of_nonneg_right h (by positivity))

#print axioms XuGap.MagneticGrid.WilsonPatch.small_factor
#print axioms XuGap.MagneticGrid.WilsonPatch.ratio_change

end XuGap.MagneticGrid.WilsonPatch
