import ActualPortGrassmannCongruence432
import ActualPortHeatPairSubsetGaussian432
/-! Exact scalar exterior generator and two-form maps in the SAME
ordered native slot instance. Generic index avoids a product-DecEq
instance accidentally replacing the ordered Fock identity. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
set_option maxHeartbeats 850000
variable {n:Type*}[Fintype n][LinearOrder n]
theorem actualPortScaleGrassGenGeneric432(a:ℂ)(i:n):
    ExteriorAlgebra.map (a • (1:Op n)).toLin'
      (actualPortGrassGen432 i)=a • actualPortGrassGen432 i:=by
  rw [actualPortGrassMapGen432]
  rw [Finset.sum_eq_single i]
  · simp [Matrix.smul_apply,Matrix.one_apply]
  · intro j hj hne
    simp [Matrix.smul_apply,Matrix.one_apply,hne]
  · simp
theorem actualPortScaleGrassFormGeneric432(a:ℂ)(C:Op n):
    ExteriorAlgebra.map (a • (1:Op n)).toLin'
      (actualPortGrassForm432 C)=a^2 • actualPortGrassForm432 C:=by
  rw [actualPortGrassMapForm432]
  have h:(a • (1:Op n))*C*(a • (1:Op n))ᵀ=a^2 • C:=by
    rw [transpose_smul,transpose_one,smul_mul_assoc,one_mul,mul_smul_comm,mul_one,smul_smul]
    rw [pow_two]
  rw [h,actualPortHeatPairFormSmul432]
end
end Paper
#print axioms Paper.actualPortScaleGrassGenGeneric432
#print axioms Paper.actualPortScaleGrassFormGeneric432
