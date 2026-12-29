import RegularFinite
import RegularInteger

/-!
# Smooth periodization with the two-plane color seam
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

theorem pull_summable (b : HasCompactSupport f) (x : Vec) :
    Summable (fun k => colorPull k f x) := by
  obtain ⟨s,h⟩ := finite_pulls (isCompact_singleton (x:=x)) b
  exact summable_of_ne_finset_zero (h x rfl)

theorem period_regular (a : ContDiff ℝ ∞ f) (b : HasCompactSupport f) :
    ContDiff ℝ ∞ (periodTest f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  obtain ⟨s,h⟩ := local_period b x
  have t : ContDiff ℝ ∞ (fun y => ∑ k ∈ s, colorPull k f y) :=
    ContDiff.sum fun k _ => regular_pull k a
  exact t.contDiffAt.congr_of_eventuallyEq h

theorem period_pull (b : HasCompactSupport f) (l : Shift) : colorPull l (periodTest f) = periodTest f := by
  funext x
  let R := (fiberAct (twistRead l x)⁻¹).toContinuousLinearMap
  change R (∑' k, colorPull k f (shiftVec l x)) = ∑' k, colorPull k f x
  rw [R.map_tsum (pull_summable b _),←(Equiv.addRight l).tsum_eq (fun k => colorPull k f x)]
  exact tsum_congr fun k => congrFun (color_pull_add k l f) x

theorem period_seam (b : HasCompactSupport f) : periodicColor (periodTest f) := by
  intro x i
  rw [←translate_axis,←pull_value (axisWinding i) (periodTest f) x,period_pull b]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.pull_summable
#print axioms XuGap.MagneticGrid.period_regular
#print axioms XuGap.MagneticGrid.period_pull
#print axioms XuGap.MagneticGrid.period_seam
