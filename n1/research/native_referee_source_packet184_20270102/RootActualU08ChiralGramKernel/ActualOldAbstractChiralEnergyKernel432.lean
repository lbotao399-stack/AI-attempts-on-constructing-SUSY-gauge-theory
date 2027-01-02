import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

noncomputable section
namespace B7ActualOldOriginalObsGauge
open scoped Matrix
variable {I:Type*}[Fintype I][DecidableEq I]
theorem actualOldAbstractChiralEnergyKernel432 (K J:Matrix I I ℂ)(m:ℝ)
    (hΓ:star K=J*K*J)
    (hc:K+star K=(2*(m:ℂ)) • (star K*K))
    (f g:I→ℂ)(σ:ℂ)(hσ:σ*σ=1)(hf:f ᵥ* J=σ • f)(hg:J*ᵥg=σ • g):
    f⬝ᵥ(K*ᵥg)=(m:ℂ)*(f⬝ᵥ((star K*K)*ᵥg)):=by
  have he:f⬝ᵥ(star K*ᵥg)=f⬝ᵥ(K*ᵥg):=by
    rw [hΓ,Matrix.dotProduct_mulVec]
    calc
      _=((f ᵥ* J) ᵥ* K)⬝ᵥ(J*ᵥg):=by
        rw [←Matrix.vecMul_vecMul,←Matrix.vecMul_vecMul,←Matrix.dotProduct_mulVec]
      _=_:=by
        rw [hf,hg,Matrix.smul_vecMul,smul_dotProduct,dotProduct_smul]
        simp only [smul_eq_mul]
        rw [Matrix.dotProduct_mulVec]
        calc
          _=(σ*σ)*(f ᵥ* K⬝ᵥg):=by ring
          _=_:=by rw [hσ,one_mul]
  have h:=congrArg (fun X:Matrix I I ℂ=>f⬝ᵥ(X*ᵥg)) hc
  simp only [Matrix.add_mulVec,Matrix.smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul,he] at h
  linear_combination h/2

theorem actualOldAbstractGramEnergy432 (K:Matrix I I ℂ)(f:I→ℂ):
    f⬝ᵥ((star K*K)*ᵥstar f)=
      star (K*ᵥstar f)⬝ᵥ(K*ᵥstar f):=by
  rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec]
  change (f ᵥ* Kᴴ)⬝ᵥ(K*ᵥstar f)=_
  rw [Matrix.vecMul_conjTranspose]
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actualOldAbstractChiralEnergyKernel432
#print axioms B7ActualOldOriginalObsGauge.actualOldAbstractGramEnergy432
