import ActualPortIndexReindex432
import ActualPortNativeFockThermal432
/-! Actual original one-particle positive heat exp under finite
coordinate re-enumeration. Exact native spectral representation
and original grow. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
noncomputable section
set_option maxHeartbeats 800000
variable {n m:Type*}[Fintype n][LinearOrder n][Fintype m][LinearOrder m][Nonempty n][Nonempty m]
theorem actualPortPackedGrowReindex432(E:m≃n)(H:Op n)(hH:IsSelfAdjoint H)(u:ℝ):
    actualIndexReindex432 E (grow H u)=grow (actualIndexReindex432 E H) u:=by
  obtain ⟨U,d,rfl⟩:=spectral_exists H hH
  rw [glacial,actualIndexReindexSpectral432,actualIndexReindexSpectral432,glacial]
  rfl
end
end Paper
#print axioms Paper.actualPortPackedGrowReindex432
