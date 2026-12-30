import RegularFiniteDirac

/-!
# Periodization intertwines the full covariant Dirac operator
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace ContDiff FourierTransform BigOperators ComplexConjugate
open MeasureTheory Topology Filter
open XuGap.NativePTransitions947 (Vec Shift shiftVec)
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2)
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 5000

variable {ε : ℝ} {u f g : Vec → Fiber}
open XuGap.NativeGridCells947 (unitCell unitMeasure unitMeasure_probability)
local instance : IsProbabilityMeasure unitMeasure := unitMeasure_probability
open Metric
variable {k l : Shift} {K L : Set Vec}

theorem period_dirac (ε : ℝ) (a : ContDiff ℝ ∞ f) (b : HasCompactSupport f) :
    continuumDirac ε (periodTest f) = periodTest (continuumDirac ε f) := by
  funext x
  obtain ⟨s,w⟩ := finite_translates (isCompact_closedBall x 1)
    (show IsCompact (tsupport f) from b)
  have c : periodTest f =ᶠ[𝓝 x] fun y => ∑ k ∈ s, colorPull k f y := by
    filter_upwards [closedBall_mem_nhds x zero_lt_one] with y h
    apply tsum_eq_sum
    intro k q
    rw [colorPull,image_eq_zero_of_nmem_tsupport (w y h k q),map_zero]
  have t : ContDiff ℝ ∞ (fun y => ∑ k ∈ s, colorPull k f y) :=
    ContDiff.sum fun k _ => regular_pull k a
  rw [dirac_local ε (period_regular a b) t c,dirac_pulls ε s a]
  symm
  apply tsum_eq_sum
  intro k q
  have z : continuumDirac ε f (shiftVec k x) = 0 := by
    by_contra h
    exact w x (mem_closedBall_self zero_le_one) k q (dirac_support ε a h)
  rw [colorPull,z,map_zero]

theorem period_equation (s : Selection) (X : CellSpace) (h : X ∈ continuumSpace s)
    (a : ContDiff ℝ ∞ f) (b : HasCompactSupport f) :
    (∫ y, ⟪X y,periodTest (continuumDirac s.ε f) y⟫_ℂ ∂unitMeasure) = 0 := by
  have r := regular_two (period_regular a b)
  have t := weak_kernel h r (period_seam b)
  rw [L2.inner_def] at t
  rw [←period_dirac s.ε a b]
  refine (integral_congr_ae ?_).trans t
  filter_upwards [field_eval (dirac_smooth s.ε r).continuous] with x p
  rw [p]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.period_dirac
#print axioms XuGap.MagneticGrid.period_equation
