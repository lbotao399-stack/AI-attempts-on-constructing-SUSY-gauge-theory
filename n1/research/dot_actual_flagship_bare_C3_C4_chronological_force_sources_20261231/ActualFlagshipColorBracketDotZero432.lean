import ActualFlagshipMixedGaugeJoint432

/-! Actual real iPauli adjoint is skew for its true color inner
product. This is the literal finite cancellation in every physical
fine curvature or transported ell row after the mixed gauge strike;
no independent row Ward premise. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix

theorem actualFlagshipColorBracketDotZero432 (u v:Fin 3→ℝ):
    (∑ c:Fin 3,v c*actualOrdinaryColorBracket u v c)=0:=by
  simp [actualOrdinaryColorBracket,actualOrdinaryPredictorLieRead,
    actualFrameLie,colorBasis,traceReal,Matrix.trace,Matrix.mul_apply,
    Matrix.sub_apply,Matrix.smul_apply,Fin.sum_univ_three,Fin.sum_univ_two,
    smul_eq_mul]
  ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFlagshipColorBracketDotZero432
