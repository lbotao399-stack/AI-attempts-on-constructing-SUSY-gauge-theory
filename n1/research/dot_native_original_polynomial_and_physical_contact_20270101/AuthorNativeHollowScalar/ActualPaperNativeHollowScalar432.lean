import YM.CF.Pastry.Puff
namespace Paper
open YM YM.CF YM.CF.Pastry YM.CF.Fock Matrix
open scoped Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
variable {I:Type*}[Fintype I][LinearOrder I]
/-- The real scalar correction lies in the actual original real even
coefficient algebra. No complex algebra instance on Dough is assumed. -/
theorem actualPaperNativeHollowReal432(z:ℝ):
    (hollow (z:ℂ):Dough I)=algebraMap ℝ (Dough I) z:=by
  apply Subtype.ext
  change (z:ℂ) • (1:FC I)=algebraMap ℝ (FC I) z
  rw [Algebra.algebraMap_eq_smul_one]
  exact Complex.coe_smul _ _
theorem actualPaperNativeHollowCrumb432(z:ℂ)(s:Finset I)(h:s≠∅):
    crumb (hollow z:Dough I).val s=0:=by
  change (z • (1:FC I)) s ∅=0
  simp [h]
theorem actualPaperNativeHollowSupported432(z:ℂ)(s:Finset I):
    Flour s (hollow z:Dough I).val:=by
  change Flour s (z • (1:FC I))
  exact Flour.grainE.smul z
end
end Paper
#print axioms Paper.actualPaperNativeHollowReal432
#print axioms Paper.actualPaperNativeHollowCrumb432
#print axioms Paper.actualPaperNativeHollowSupported432
