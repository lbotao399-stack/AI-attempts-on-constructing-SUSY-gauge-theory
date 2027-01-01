import ActualPaperNativeHollowScalar432
import YM.CF.Pastry.Pie
set_option autoImplicit false
namespace Paper
open YM YM.CF YM.CF.Pastry YM.CF.Fock NormedSpace Matrix
open scoped Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
variable {I J:Type*}[Fintype I][LinearOrder I][Fintype J][LinearOrder J]
def actualPaperNativeScalarMold432:ℝ→L[ℝ] Dough I:=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (1:Dough I)
theorem actualPaperNativeScalarMoldHollow432(r:ℝ):
    actualPaperNativeScalarMold432 (I:=I) r=hollow (r:ℂ):=by
  apply Subtype.ext
  change r • 1=(r:ℂ) • (1:FC I)
  exact (Complex.coe_smul ..).symm
theorem actualPaperNativeHollowPane432(z:ℂ):
    pane (hollow z:Dough I)=z:=by
  change (z • (1:FC I)) ∅ ∅=z
  simp
theorem actualPaperNativeCookHollow432(v:Poly I J)(z:ℂ):
    v.cook (hollow z)=z • 1:=by
  change v.eval (z • (1:FC I))=_
  rw [map_smul,v.eval_one]
/-- Scalar plate in the actual coefficient algebra has exactly the
classical exponential factor after the literal native cook substitution. -/
theorem actualPaperNativeCookScalarBoard432(v:Poly I J)(a b:ℝ):
    v.cook (exp (hollow (a:ℂ):Dough I)*hollow (b:ℂ)) =
      ((Real.exp a*b:ℝ):ℂ) • 1:=by
  letI : NormedAlgebra ℚ (Dough I):=NormedAlgebra.restrictScalars ℚ ℝ (Dough I)
  letI : NormedAlgebra ℚ (FC J):=NormedAlgebra.restrictScalars ℚ ℂ (FC J)
  rw [map_mul,v.rising,actualPaperNativeCookHollow432,actualPaperNativeCookHollow432]
  let f:ℂ→+*FC J:=algebraMap ℂ _
  have hf(t:ℂ):f t=t • 1:=Algebra.algebraMap_eq_smul_one _
  have hc:Continuous f:=by
    rw [show (f:ℂ→FC J)=fun t=>t • 1 from funext hf]
    exact continuous_id.smul continuous_const
  rw [←hf (a:ℂ),←map_exp f hc,hf]
  rw [←Complex.exp_eq_exp_ℂ,←Complex.ofReal_exp,
    Algebra.smul_mul_assoc,Algebra.mul_smul_comm,one_mul,smul_smul,←Complex.ofReal_mul]
end
end Paper
#print axioms Paper.actualPaperNativeHollowPane432
#print axioms Paper.actualPaperNativeCookHollow432
#print axioms Paper.actualPaperNativeCookScalarBoard432
#print axioms Paper.actualPaperNativeScalarMoldHollow432
