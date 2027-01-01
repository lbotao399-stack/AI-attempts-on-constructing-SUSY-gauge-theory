import ActualPortTargetProperShapeCovariance432
import ActualPortShapeUnitaryCFC432
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/-! Actual finite target ordinary CFC overlap and auxiliary tanh
operator/logcosh determinant scalar covary under the SAME actual
proper native shape unitary at the same physical AP cut. No fitting,
gauge measure transport or marked label rotation claimed here. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.Scroll YM.CF.Fock YM.CF.SU YM.Lattice Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder Kronecker
attribute [local instance] opCStarAlgebra
noncomputable section
set_option maxHeartbeats 1000000

variable {N:Side}
def actualPortTargetFineH432(d:Site N)(V:TargetNativeGaugeField (N*2)):Op (Tx N (Fin 3)):=
  (frame actualPortTargetMatrixAdjointHom432 (actualPortTargetFineLink432 V) d).H

def actualPortTargetAuxHeatOperator432(d:Site N)(u m:ℝ)(V:TargetNativeGaugeField (N*2)):Op (Tx N (Fin 3)):=
  (m:ℂ) • 1 + (1/2:ℝ) • (1+spin N (Fin 3) grading*
    cfc (fun h:ℝ=>Real.tanh (u*h/2)) (actualPortTargetFineH432 d V))

def actualPortTargetAuxHeatWeight432(d:Site N)(u:ℝ)(V:TargetNativeGaugeField (N*2)):ℝ:=
  Real.exp ((Matrix.trace (cfc (fun h:ℝ=>Real.log (Real.cosh (u*h/2))) (actualPortTargetFineH432 d V))).re/2)

theorem actualPortTargetShapeAuxHeatOperator432(a:Shape)(S:UNI SpinIdx)(h:JetS a.s false false S)
    (U:Bkg (More N))(d:Site N)(u m:ℝ):
    twist (actualPortNativeShapeRealCut432 N a S d)
      (actualPortTargetAuxHeatOperator432 d u m (actualPortNativeGaugeField432 U))=
      actualPortTargetAuxHeatOperator432 d u m (actualPortNativeGaugeField432 (stir inert a U)):=by
  have hc:Continuous (fun x:ℝ=>u*x/2):=(continuous_const.mul continuous_id).div_const _
  have hf:Continuous (fun x:ℝ=>Real.tanh (u*x/2)):=by
    simp only [Real.tanh_eq_sinh_div_cosh]
    exact (Real.continuous_sinh.comp hc).div (Real.continuous_cosh.comp hc) (fun x=>(Real.cosh_pos _).ne')
  have hA:IsSelfAdjoint (actualPortTargetFineH432 d (actualPortNativeGaugeField432 U)):=
    (frame actualPortTargetMatrixAdjointHom432 (actualPortTargetFineLink432 (actualPortNativeGaugeField432 U)) d).selfadjoint
  have hH:twist (actualPortNativeShapeRealCut432 N a S d) (actualPortTargetFineH432 d (actualPortNativeGaugeField432 U))=
    actualPortTargetFineH432 d (actualPortNativeGaugeField432 (stir inert a U)):=
    actualPortNativeShapeMatrixHermitian432 a S h U d
  unfold actualPortTargetAuxHeatOperator432
  have hm:(m:ℂ) • (1:Op (Tx N (Fin 3)))=m • (1:Op (Tx N (Fin 3))):=rfl
  simp only [hm,map_add,map_smul,map_one,map_mul,actualPortNativeShapeRealGrading432 a S h d]
  rw [actualPortShapeUnitaryCFC432 _ _ hA _ hf,hH]

theorem actualPortTargetShapeAuxHeatWeight432(a:Shape)(S:UNI SpinIdx)(h:JetS a.s false false S)
    (U:Bkg (More N))(d:Site N)(u:ℝ):
    actualPortTargetAuxHeatWeight432 d u (actualPortNativeGaugeField432 U)=
      actualPortTargetAuxHeatWeight432 d u (actualPortNativeGaugeField432 (stir inert a U)):=by
  have hc:Continuous (fun x:ℝ=>u*x/2):=(continuous_const.mul continuous_id).div_const _
  have hf:Continuous (fun x:ℝ=>Real.log (Real.cosh (u*x/2))):=
    (Real.continuous_cosh.comp hc).log (fun x=>(Real.cosh_pos _).ne')
  have hA:IsSelfAdjoint (actualPortTargetFineH432 d (actualPortNativeGaugeField432 U)):=
    (frame actualPortTargetMatrixAdjointHom432 (actualPortTargetFineLink432 (actualPortNativeGaugeField432 U)) d).selfadjoint
  have hH:twist (actualPortNativeShapeRealCut432 N a S d) (actualPortTargetFineH432 d (actualPortNativeGaugeField432 U))=
    actualPortTargetFineH432 d (actualPortNativeGaugeField432 (stir inert a U)):=
    actualPortNativeShapeMatrixHermitian432 a S h U d
  unfold actualPortTargetAuxHeatWeight432
  rw [←hH,←actualPortShapeUnitaryCFC432 _ _ hA _ hf,Fock.trace_twist]


end
end Paper
#print axioms Paper.actualPortTargetShapeAuxHeatOperator432
#print axioms Paper.actualPortTargetShapeAuxHeatWeight432
