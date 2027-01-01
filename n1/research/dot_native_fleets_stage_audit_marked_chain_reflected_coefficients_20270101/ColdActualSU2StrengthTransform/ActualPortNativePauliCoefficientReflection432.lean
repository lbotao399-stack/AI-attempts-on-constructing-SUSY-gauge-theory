import ActualPortPhysicalStrengthGauge432
import Mathlib.LinearAlgebra.Matrix.Adjugate
/-! Exact native SU2 Pauli strength coefficient reverses sign under
a group-valued plaquette inverse. All matrices are the original
fundamental representation; no continuum approximation. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.Lattice Matrix Finset
open scoped Classical BigOperators Matrix
noncomputable section
set_option maxHeartbeats 450000

def actualPortNativePauliCoefficient432(g:YM.CF.SU.E)(a:Fin 3):ℂ:=
  trace (actualPortTargetPauli432 a*YM.CF.SU.fund g)/(2*Complex.I)

theorem actualPortNativeFundInverseTrace432(g:YM.CF.SU.E):
    YM.CF.SU.fund g⁻¹=(trace (YM.CF.SU.fund g)) • (1:Matrix (Fin 2) (Fin 2) ℂ) - YM.CF.SU.fund g:=by
  let M:=YM.CF.SU.fund g
  have hU:star M*M=1:=mem_unitaryGroup_iff'.mp (YM.CF.SU.fund_U g)
  have hd:M.det=1:=YM.CF.SU.fund_det g
  have hA:M*M.adjugate=1:=by rw [Matrix.mul_adjugate,hd,one_smul]
  have hs:star M=M.adjugate:=by
    calc
      star M=star M*(M*M.adjugate):=by rw [hA,mul_one]
      _=(star M*M)*M.adjugate:=by rw [mul_assoc]
      _=M.adjugate:=by rw [hU,one_mul]
  rw [YM.CF.SU.fund_inv]
  change star M=(trace M) • 1-M
  rw [hs,Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply,trace_fin_two] <;> ring

theorem actualPortNativePauliCoefficientInverse432(g:YM.CF.SU.E)(a:Fin 3):
    actualPortNativePauliCoefficient432 g⁻¹ a= -actualPortNativePauliCoefficient432 g a:=by
  unfold actualPortNativePauliCoefficient432
  rw [actualPortNativeFundInverseTrace432,Matrix.mul_sub,Matrix.mul_smul,mul_one,Matrix.trace_sub,
    Matrix.trace_smul,actualPortPauliTraceless432,smul_zero,zero_sub,neg_div]
end
end Paper
#print axioms Paper.actualPortNativeFundInverseTrace432
#print axioms Paper.actualPortNativePauliCoefficientInverse432
