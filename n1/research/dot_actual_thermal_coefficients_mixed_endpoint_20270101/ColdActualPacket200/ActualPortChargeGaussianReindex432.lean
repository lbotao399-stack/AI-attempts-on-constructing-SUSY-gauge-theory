import ActualPortGrassmannCongruence432
import ActualPortGrassExteriorReindex432
/-! Generic exact quadratic transport under finite unitary-transpose
basis and actual coordinate equivalence, to be instantiated by the
literal physical Single/helix map. No phase or rank assumption. -/
namespace Paper
open YM YM.CF Matrix
noncomputable section
set_option maxHeartbeats 700000
variable {n m:Type*}[Fintype n][LinearOrder n][Fintype m][LinearOrder m]
theorem actualPortChargeGaussianReindex432(S C A:Op n)(e:n≃m)(R:Op m)(r:ℂ)
    (hA:Sᵀ*C*S=A)(hR:(fun i j=>A (e.symm i) (e.symm j))=R):
    actualPortExteriorReindex432 e
      (ExteriorAlgebra.map Sᵀ.toLin' (actualPortGrassGaussian432 (r • C)))=
      actualPortGrassGaussian432 (r • R):=by
  rw [actualPortGrassMapGaussian432,transpose_transpose,mul_smul_comm,smul_mul_assoc,hA,
    actualPortExteriorReindexGaussian432]
  change actualPortGrassGaussian432 (r • (fun i j=>A (e.symm i) (e.symm j)))=_
  rw [hR]
  congr 1 <;> try congr 1 <;> try exact Subsingleton.elim _ _
end
end Paper
#print axioms Paper.actualPortChargeGaussianReindex432
