import Regularity.Radius

/-!
# A radial cutoff equal to one between the two transition annuli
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


def ramp (y : ℝ) : ℝ := Real.smoothTransition (y-1)

theorem ramp_smooth : ContDiff ℝ ∞ ramp :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem ramp_low {s : ℝ} (h : s ≤ 1) : ramp s = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)

theorem ramp_high {s : ℝ} (h : 2 ≤ s) : ramp s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ s-1)

def window (z t : ℝ) : ℝ := ramp (t/z) * (1-ramp (t/16))

theorem window_smooth (z : ℝ) : ContDiff ℝ ∞ (window z) :=
  (ramp_smooth.comp (contDiff_id.div_const z)).mul
    (contDiff_const.sub (ramp_smooth.comp (contDiff_id.div_const _)))

theorem window_start {z q : ℝ} (p : 0 < z) (h : q ≤ z) : window z q = 0 := by
  rw [window,ramp_low ((div_le_one p).mpr h),zero_mul]

theorem window_end (z : ℝ) {q : ℝ} (h : 32 ≤ q) : window z q = 0 := by
  rw [window,ramp_high (show 2 ≤ q/16 by linarith),sub_self,mul_zero]

theorem window_middle {z q : ℝ} (p : 0 < z) (h : 2*z ≤ q) (e : q ≤ 16) :
    window z q = 1 := by
  rw [window,ramp_high ((le_div_iff₀ p).mpr h),ramp_low (show q/16 ≤ 1 by linarith),
    sub_zero,one_mul]

theorem window_d_start {z q : ℝ} (p : 0 < z) (h : q < z) : deriv (window z) q = 0 := by
  have e : window z =ᶠ[𝓝 q] fun _ => 0 := by
    filter_upwards [gt_mem_nhds h] with r hr
    exact window_start p (le_of_lt hr)
  exact e.deriv_eq.trans (deriv_const q _)

theorem window_d_end (z : ℝ) {q : ℝ} (h : 32 < q) : deriv (window z) q = 0 := by
  have e : window z =ᶠ[𝓝 q] fun _ => 0 := by
    filter_upwards [lt_mem_nhds h] with r hr
    exact window_end z (le_of_lt hr)
  exact e.deriv_eq.trans (deriv_const q _)

theorem window_d_middle {z q : ℝ} (p : 0 < z) (h : 2*z < q) (d : q < 16) :
    deriv (window z) q = 0 := by
  have e : window z =ᶠ[𝓝 q] fun _ => 1 := by
    filter_upwards [lt_mem_nhds h,gt_mem_nhds d] with r a b
    exact window_middle p (le_of_lt a) (le_of_lt b)
  exact e.deriv_eq.trans (deriv_const q _)

#print axioms XuGap.MagneticGrid.Regularity.ramp
#print axioms XuGap.MagneticGrid.Regularity.ramp_smooth
#print axioms XuGap.MagneticGrid.Regularity.ramp_low
#print axioms XuGap.MagneticGrid.Regularity.ramp_high
#print axioms XuGap.MagneticGrid.Regularity.window
#print axioms XuGap.MagneticGrid.Regularity.window_smooth
#print axioms XuGap.MagneticGrid.Regularity.window_start
#print axioms XuGap.MagneticGrid.Regularity.window_end
#print axioms XuGap.MagneticGrid.Regularity.window_middle
#print axioms XuGap.MagneticGrid.Regularity.window_d_start
#print axioms XuGap.MagneticGrid.Regularity.window_d_end
#print axioms XuGap.MagneticGrid.Regularity.window_d_middle

end XuGap.MagneticGrid.Regularity
