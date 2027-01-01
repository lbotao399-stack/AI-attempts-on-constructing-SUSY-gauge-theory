import ActualPortTargetProperShapeHeat432
import ActualPortCenteredAdditiveRoot432
/-! True actual target additive mass is the same finite CFC H,
not a second fitted mass. The centered raw PRE quadratic is exactly
the scalar-rescaled literal additive target. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.SU YM.Lattice Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder
noncomputable section
set_option maxHeartbeats 650000
variable {N:Side}
theorem actualPortTargetHeatAdditiveLiteral432(d:Site N)(u mu:ℝ)(hmu: -1<mu)
    (V:TargetNativeGaugeField (N*2))(C:Op (Tx N (Fin 3))):
    let r:ℂ:=(mu/(1+mu):ℝ)
    ((1+mu:ℝ):ℂ) • ((1-r) • (C*actualPortTargetAuxHeatOperator432 d u 0 V)+r • C)=
      C*actualPortTargetAuxHeatOperator432 d u mu V:=by
  intro r
  rw [actualPortCenteredAdditiveQuadratic432 mu hmu C (actualPortTargetAuxHeatOperator432 d u 0 V)]
  congr 1
  unfold actualPortTargetAuxHeatOperator432
  simp
  abel
end
end Paper
#print axioms Paper.actualPortTargetHeatAdditiveLiteral432
