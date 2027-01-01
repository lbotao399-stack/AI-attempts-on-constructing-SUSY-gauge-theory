import YM.CF.Fock.Glacier
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
/-! Generic exact native finite matrix unitary CFC covariance. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder
attribute [local instance] opCStarAlgebra
noncomputable section
set_option maxHeartbeats 700000
theorem actualPortShapeUnitaryCFC432 {n:Type*}[Fintype n][DecidableEq n][Nonempty n]
    (W:UNI n)(A:Op n)(hA:IsSelfAdjoint A)(f:ℝ→ℝ)(hf:Continuous f):
    twist W (cfc f A)=cfc f (twist W A):=by
  have hW:IsSelfAdjoint (twist W A):=by
    rw [isSelfAdjoint_iff,←map_star,hA.star_eq]
  exact StarAlgHomClass.map_cfc (twist W) f A hf.continuousOn (breeze W) hA hW

end
end Paper
#print axioms Paper.actualPortShapeUnitaryCFC432
