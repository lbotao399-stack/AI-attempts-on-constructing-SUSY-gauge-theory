import Regularity.Window

/-!
# A common derivative bound in logarithmic scale
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open Matrix
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.NativePTransitions947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2 fundamental colorBasis)
open Finset

open XuGap.NativeGridCells947 (unitCell unitMeasure unitMeasure_probability)


def costSlope (z q : ℝ) := 2 * q * deriv (window z) q

theorem log_bound : ∃ L : ℝ, 0 ≤ L ∧ ∀ y ∈ Set.Icc (1:ℝ) 2, |2*y*deriv ramp y| ≤ L := by
  have c : Continuous (fun y => 2*y*deriv ramp y) :=
    (continuous_const.mul continuous_id).mul (ramp_smooth.continuous_deriv (by simp))
  obtain ⟨L,h⟩ := (isCompact_Icc (a:=(1:ℝ)) (b:=2)).exists_bound_of_continuousOn
    c.continuousOn
  exact ⟨max L 0,le_max_right _ _,fun y hy => (h y hy).trans (le_max_left _ _)⟩

theorem ramp_scaled (z q : ℝ) :
    HasDerivAt (fun y => ramp (y/z)) (deriv ramp (q/z) * (1/z)) q := by
  have t := ((ramp_smooth.differentiable (by simp)) (q/z)).hasDerivAt.comp q
    ((hasDerivAt_id' q).div_const z)
  exact t

variable {z q L : ℝ} (p : 0 < z) (m : z ≤ 1)
    (l : ∀ y ∈ Set.Icc (1:ℝ) 2, |2*y*deriv ramp y| ≤ L)
include p m l

theorem slope_small (h : z ≤ q) (b : q ≤ 2*z) : |costSlope z q| ≤ L := by
  have e : window z =ᶠ[𝓝 q] fun y => ramp (y/z) := by
    filter_upwards [gt_mem_nhds (show q < 16 by linarith)] with y hy
    rw [window,ramp_low (show y/16 ≤ 1 by linarith),sub_zero,mul_one]
  rw [costSlope,e.deriv_eq,(ramp_scaled z q).deriv]
  convert l (q/z) ⟨(one_le_div p).mpr h,(div_le_iff₀ p).mpr b⟩ using 2
  ring

theorem slope_large (h : 16 ≤ q) (b : q ≤ 32) : |costSlope z q| ≤ L := by
  have e : window z =ᶠ[𝓝 q] fun y => 1 - ramp (y/16) := by
    filter_upwards [lt_mem_nhds (show 2*z < q by linarith)] with y hy
    rw [window,ramp_high ((le_div_iff₀ p).mpr (le_of_lt hy)),one_mul]
  rw [costSlope,e.deriv_eq,((ramp_scaled 16 q).const_sub 1).deriv,mul_neg,abs_neg]
  convert l (q/16) ⟨by linarith,by linarith⟩ using 2
  ring

#print axioms XuGap.MagneticGrid.Regularity.costSlope
#print axioms XuGap.MagneticGrid.Regularity.log_bound
#print axioms XuGap.MagneticGrid.Regularity.ramp_scaled
#print axioms XuGap.MagneticGrid.Regularity.slope_small
#print axioms XuGap.MagneticGrid.Regularity.slope_large

end XuGap.MagneticGrid.Regularity
