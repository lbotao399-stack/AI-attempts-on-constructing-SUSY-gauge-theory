import TwistedVacuum.Series
import XuGap.ActualU1GaugeContinuityU01

/-! The Wilson exponential is of positive type at every nonnegative coupling. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open scoped ComplexConjugate
open XuGap.ActualU1GaugeAdmissionU01
variable {ι : Type} [Fintype ι]


theorem dotTrace (U V : Mat2) :
    traceReal (star U * V) =
      ∑ a, ∑ b, ((U b a).re * (V b a).re + (U b a).im * (V b a).im) := by
  simp [traceReal, Matrix.trace, Matrix.mul_apply, Matrix.star_apply,
    Complex.re_sum, Complex.mul_re]

theorem traceGram (x : ι → SU2) :
    Multiplier (fun i j => traceReal (fundamental ((x i)⁻¹ * x j))) := by
  simp only [fund_mul, fund_inv, dotTrace]
  refine multiplier_sum _ (fun a i j => ∑ b, ((fundamental (x i) b a).re *
    (fundamental (x j) b a).re + (fundamental (x i) b a).im *
    (fundamental (x j) b a).im)) ?_
  intro a _
  refine multiplier_sum _ (fun b i j => (fundamental (x i) b a).re *
    (fundamental (x j) b a).re + (fundamental (x i) b a).im *
    (fundamental (x j) b a).im) ?_
  intro b _
  exact (rankOne (fun i => (fundamental (x i) b a).re)).add
    (rankOne (fun i => (fundamental (x i) b a).im))

theorem wilsonGram (x : ι → SU2) {β : ℝ} (hb : 0 ≤ β) :
    Multiplier (fun i j => Real.exp (β / 2 * traceReal (fundamental ((x i)⁻¹ * x j)))) :=
  ((traceGram x).scale (div_nonneg hb zero_le_two)).exp

#print axioms TwistedVacuum.dotTrace
#print axioms TwistedVacuum.traceGram
#print axioms TwistedVacuum.wilsonGram

end TwistedVacuum
end
