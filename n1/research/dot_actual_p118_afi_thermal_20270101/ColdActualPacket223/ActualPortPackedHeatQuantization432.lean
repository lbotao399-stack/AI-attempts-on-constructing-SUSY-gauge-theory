import ActualPortTargetHeatCFCTranspose432
import YM.CF.Fock.Pairs
import Mathlib.Analysis.SpecialFunctions.Exp
/-! Exact actual heat quantization of the pair ket.  The same H
CFC exp(sH) acts by native quant and literal pair_cov; the
quaternionic transpose identity gives exp(2sH) J, with no Safe.
The later genuine paired spectral roster supplies the weighted list. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder
attribute [local instance] opCStarAlgebra
noncomputable section
set_option maxHeartbeats 950000
variable {n:Type*}[Fintype n][LinearOrder n][Nonempty n]
theorem actualPortPackedHeatQuantization432(H J:Op n)(hH:IsSelfAdjoint H)
    (hJ:J*J= -1)(hHJ:Hᵀ*J=J*H)(s:ℝ):
    acts (quant (cfc (fun x:ℝ=>Real.exp (s*x)) H)) (pairWave J)=
      pairWave (cfc (fun x:ℝ=>Real.exp (2*(s*x))) H*J):=by
  let E:=cfc (fun x:ℝ=>Real.exp (s*x)) H
  have ht:Eᵀ*J=J*E:=actualPortTargetCFCTransposeIntertwine432 H J hH hHJ _
  have hj:J*Eᵀ=E*J:=by
    calc
      _= -(J*Eᵀ*(J*J)):=by rw [hJ,mul_neg,mul_one,neg_neg]
      _= -(J*(Eᵀ*J)*J):=by noncomm_ring
      _= -(J*(J*E)*J):=by rw [ht]
      _= -((J*J)*(E*J)):=by noncomm_ring
      _=_:=by rw [hJ,neg_mul,one_mul,neg_neg]
  have he:E*E=cfc (fun x:ℝ=>Real.exp (2*(s*x))) H:=by
    unfold E
    rw [←cfc_mul (fun x:ℝ=>Real.exp (s*x)) (fun x:ℝ=>Real.exp (s*x)) H (by fun_prop) (by fun_prop)]
    apply cfc_congr
    intro x hx
    change Real.exp (s*x)*Real.exp (s*x)=Real.exp (2*(s*x))
    rw [←Real.exp_add]
    congr 1
    ring
  rw [pair_cov]
  congr 1
  change E*J*Eᵀ=_
  calc
    _=E*(J*Eᵀ):=by noncomm_ring
    _=E*E*J:=by rw [hj];noncomm_ring
    _=_:=by rw [he]
end
end Paper
#print axioms Paper.actualPortPackedHeatQuantization432
