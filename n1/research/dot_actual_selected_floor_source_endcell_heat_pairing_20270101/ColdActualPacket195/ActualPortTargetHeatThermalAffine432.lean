import ActualPortTargetProperShapeHeat432
import ActualPortNativeChiralCharge432
/-! The actual physical target thermal massless quadratic is the
literal constant base plus J times the same tanh occupation.
This is the affine matrix needed by the exact paired subset read. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.SU YM.Lattice Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder Kronecker
noncomputable section
set_option maxHeartbeats 850000
variable {N:Side}
theorem actualPortTargetHeatThermalAffine432(U:Bkg (More N))(d:Site N)(u:ℝ):
    let C:=spin N (Fin 3) actualPortTargetChargeLight432
    let J:=spin N (Fin 3) spinJ
    let H:=actualPortTargetFineH432 d (actualPortNativeGaugeField432 U)
    let T:=cfc (fun h:ℝ=>Real.tanh (u*h/2)) H
    C*actualPortTargetAuxHeatOperator432 d u 0 (actualPortNativeGaugeField432 U)=
      (1/2:ℝ) • (C-J)+J*((1/2:ℝ) • ((1:Op (Tx N (Fin 3)))+T)):=by
  intro C J H T
  let G:=spin N (Fin 3) grading
  have hCG:C*G=J:=by
    unfold C G J
    rw [spin_mul]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [actualPortTargetChargeLight432,grading,spinJ,Matrix.mul_apply,Fin.sum_univ_four]
  change C*((0:ℂ) • 1+(1/2:ℝ) • (1+G*T))=_
  rw [zero_smul,zero_add,mul_smul_comm,mul_add,mul_one,←mul_assoc,hCG,
    mul_smul_comm,mul_add,mul_one]
  module
end
end Paper
#print axioms Paper.actualPortTargetHeatThermalAffine432
