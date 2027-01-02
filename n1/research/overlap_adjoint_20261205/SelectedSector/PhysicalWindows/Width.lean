import PhysicalWindows.Radius
import WindowJets.Native

/-! Uniform numerical window radius and upper width from the original zeroth-order inverse. The shell sum and the threshold are independent of the period. -/
namespace XuGap.PhysicalWindows
noncomputable section
open scoped BigOperators

open WindowJets ActualPhysicalWindowResidual851
open OccupiedCover ActualNativeFaceSelectorBall851 Sprint19
variable {l m : ℕ} [NeZero l] [NeZero m] {o : Index}
    {ρ μ M r y s : ℝ}

def series (l : ℕ) (ρ μ M : ℝ) :=
  total l (exponent ρ μ M M - 2*decay ρ μ M M)

def absolute (l : ℕ) (ρ μ M : ℝ) :=
  mass ρ μ M M (series l ρ μ M)

def radius (l : ℕ) (ρ μ M : ℝ) :=
  threshold (decay ρ μ M M) M M (absolute l ρ μ M)

def width (l : ℕ) (ρ μ M s : ℝ) :=
  s * (absolute l ρ μ M + 1/(2*M))

variable (spec : Spectral (distance l m o) ρ μ M M)

include spec in
theorem absolute_nn : 0 ≤ absolute l ρ μ M :=
  mul_nonneg (mul_nonneg (inv_nonneg.mpr spec.size) spec.constants.2) (total_nn _ _)

include spec in
theorem margin (h : radius l ρ μ M ≤ r) :
    discrepancy (decay ρ μ M M) (r/25) M (absolute l ρ μ M) ≤ 1/(2*M) :=
  threshold_bound (div_pos (lt_min spec.positive spec.constants.1) (by norm_num))
    (spec.gap.trans spec.high) spec.size (absolute_nn spec) h

include spec in
theorem width_control {β : ℂ} (hy : 0 < y) (hz : 0 < β.re) (hs : y/β.re ≤ s)
    (h : radius l ρ μ M ≤ r) :
    y/β.re*ceiling (decay ρ μ M M) (r/25) M (absolute l ρ μ M) ≤ width l ρ μ M s :=
  (bound_width hy hz (margin spec h)).trans (mul_le_mul_of_nonneg_right hs
    (add_nonneg (absolute_nn spec) (div_nonneg zero_le_one (mul_nonneg (by norm_num) spec.size))))

end
end XuGap.PhysicalWindows
#print axioms XuGap.PhysicalWindows.series
#print axioms XuGap.PhysicalWindows.absolute
#print axioms XuGap.PhysicalWindows.radius
#print axioms XuGap.PhysicalWindows.width
#print axioms XuGap.PhysicalWindows.absolute_nn
#print axioms XuGap.PhysicalWindows.margin
#print axioms XuGap.PhysicalWindows.width_control
