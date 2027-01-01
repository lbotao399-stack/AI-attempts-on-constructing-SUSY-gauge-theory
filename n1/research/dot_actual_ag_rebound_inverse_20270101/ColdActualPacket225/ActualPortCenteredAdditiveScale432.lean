import ActualPortGrassmannCongruence432
import ActualPortBerezinCovariance432
/-! Finite actual exterior scaling from affine C A=(1-m) C(D+mu)
to literal additive recipient. Entire arbitrary mark is scaled by
one fixed exterior map; no division by a physical fibre. -/
namespace Paper
open YM YM.CF Matrix
noncomputable section
set_option maxHeartbeats 550000
variable {n:Type*}[Fintype n][LinearOrder n]

theorem actualPortCenteredAdditiveScale432(K:Op n)(q a:ℂ)
    (ha:a≠0)(h:a*a*q=1)(O:actualPortGrass432 n):
    actualPortBerezinLight432 (actualPortGrassGaussian432 (q • K)*O)=
      (a^Fintype.card n)⁻¹*
      actualPortBerezinLight432 (actualPortGrassGaussian432 K*
        ExteriorAlgebra.map (a • (1:Op n)).toLin' O):=by
  let W:=a • (1:Op n)
  have hW:Wᵀ=W:=by simp [W,transpose_smul,transpose_one]
  have hK:W*(q • K)*Wᵀ=K:=by
    rw [hW]
    unfold W
    simp only [smul_mul_assoc,mul_smul_comm,one_mul,mul_one,smul_smul]
    have h':a*(q*a)=1:=by linear_combination h
    rw [h',one_smul]
  have hB:=actualPortBerezinMapApply432 W.toLin' (actualPortGrassGaussian432 (q • K)*O)
  rw [LinearMap.det_toLin',map_mul] at hB
  have hg:ExteriorAlgebra.map W.toLin' (actualPortGrassGaussian432 (q • K))=
      actualPortGrassGaussian432 (W*(q • K)*Wᵀ):=by
    convert actualPortGrassMapGaussian432 W (q • K) using 1
  rw [hg,hK] at hB
  have hdet:det W=a^Fintype.card n:=by simp [W,det_smul]
  rw [hdet] at hB
  change _=(a^Fintype.card n)⁻¹*actualPortBerezinLight432
    (actualPortGrassGaussian432 K*ExteriorAlgebra.map W.toLin' O)
  rw [hB,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ ha),one_mul]

end
end Paper
#print axioms Paper.actualPortCenteredAdditiveScale432
