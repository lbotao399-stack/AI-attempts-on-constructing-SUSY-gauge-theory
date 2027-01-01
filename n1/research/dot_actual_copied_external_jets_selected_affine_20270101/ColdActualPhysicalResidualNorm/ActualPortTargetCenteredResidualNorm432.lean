import ActualPortTargetProperShapeHeat432
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.Complex.Trigonometric
/-! Actual target finite heat residual R=1-D has norm ≤1 for all
raw doubled fields and real heat time. This pays the genuine
Neumann-centered |m|<1 branch with no spectral Safe hypothesis. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.SU YM.Lattice Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder
attribute [local instance] opCStarAlgebra
noncomputable section
set_option maxHeartbeats 650000
variable {N:Side}

theorem actualPortTargetCenteredResidualNorm432(U:Bkg (More N))(d:Site N)(u:ℝ):
    ‖1-actualPortTargetAuxHeatOperator432 d u 0 (actualPortNativeGaugeField432 U)‖≤1:=by
  let H:=actualPortTargetFineH432 d (actualPortNativeGaugeField432 U)
  let G:=spin N (Fin 3) grading
  let T:=cfc (fun h:ℝ=>Real.tanh (u*h/2)) H
  have hT:‖T‖≤1:=norm_cfc_le (by norm_num) (fun x _=>by
    rw [Real.norm_eq_abs];exact (Real.abs_tanh_lt_one _).le)
  have hg:‖G‖=1:=
    (frame actualPortTargetMatrixAdjointHom432 (actualPortTargetFineLink432 (actualPortNativeGaugeField432 U)) d).chir_norm
  have he:1-actualPortTargetAuxHeatOperator432 d u 0 (actualPortNativeGaugeField432 U)=
      (1/2:ℝ) • ((1:Op (Tx N (Fin 3)))-G*T):=by
    unfold actualPortTargetAuxHeatOperator432
    change 1-((0:ℂ) • 1+(1/2:ℝ) • (1+G*T))=_
    rw [zero_smul,zero_add]
    module
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num:0≤(1/2:ℝ))]
  calc
    _≤(1/2:ℝ)*(‖(1:Op (Tx N (Fin 3)))‖+‖G*T‖):=mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
    _≤(1/2:ℝ)*(1+‖G‖*‖T‖):=by rw [norm_one];gcongr;exact norm_mul_le _ _
    _≤1:=by rw [hg,one_mul];linarith
end
end Paper
#print axioms Paper.actualPortTargetCenteredResidualNorm432
