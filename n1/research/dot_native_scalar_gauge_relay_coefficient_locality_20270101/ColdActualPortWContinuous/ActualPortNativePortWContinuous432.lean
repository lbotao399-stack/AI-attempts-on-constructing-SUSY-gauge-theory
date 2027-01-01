import YM.CF.Sedge.Pause
namespace Paper
open YM YM.CF YM.CF.Fock Matrix
open scoped Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
set_option maxHeartbeats 150000
theorem actualPortNativePortWContinuous432 {n m:Type*}[Fintype n][Fintype m][LinearOrder n][LinearOrder m]
    (f:n≃m):Continuous (fun A:Op n=>portW f A):=by
  refine continuous_matrix fun i j=>?_
  change Continuous (fun A:Op n=> A (f.symm i) (f.symm j))
  exact continuous_id.matrix_elem _ _
end
end Paper
#print axioms Paper.actualPortNativePortWContinuous432
