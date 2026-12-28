import XuGap.MatrixLink
import XuGap.ActualFiniteSU2OverlapU01

/-!
# No relative factor in the gauge weight

The donor cutoff uses a strict inequality in the trace. Its value
at equality is the zero value of the smooth extension.
-/

noncomputable section
open Matrix MeasureTheory
open scoped Quaternion
namespace XuGap
open ActualFiniteSU2OverlapU01

theorem matrixLink_fundamental (u : GaugeSU) :
    fundamental (matrixLink u) = spinDoublet u := rfl

theorem matrixLink_trace (u : GaugeSU) :
    traceReal (spinDoublet u) = doubletTrace u := by
  rw [traceReal,spinDoublet_trace,Complex.ofReal_re]

theorem matrixLink_bump (u : GaugeSU) :
    cutoffBump (spinDoublet u) = linkCollar u := by
  rw [cutoffBump,matrixLink_trace,linkCollar,expNegInvGlue]
  split_ifs <;> first | rfl | exfalso; linarith

theorem matrixLink_collar (u : GaugeSU) : collar (spinDoublet u) = linkCorrelation u := by
  rw [collar,gaugeHaar,← matrixLink_integral]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun v => ?_
  change cutoffBump (spinDoublet v) *
    cutoffBump (star (spinDoublet u) * spinDoublet v) = linkCollar v * linkCollar (u⁻¹*v)
  rw [← spinDoublet_star, ← spinDoublet_mul,matrixLink_bump]
  exact congrArg (linkCollar v * ·) (matrixLink_bump (u⁻¹*v))

theorem matrixLink_weight (β : ℝ) (u : GaugeSU) :
    plaquetteWeight β (spinDoublet u) = faceWeight β u := by
  rw [plaquetteWeight,matrixLink_trace,matrixLink_collar,faceWeight]

end XuGap

#print axioms XuGap.matrixLink_fundamental
#print axioms XuGap.matrixLink_trace
#print axioms XuGap.matrixLink_bump
#print axioms XuGap.matrixLink_collar
#print axioms XuGap.matrixLink_weight
