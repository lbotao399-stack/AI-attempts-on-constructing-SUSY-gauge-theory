import XuGap.ActualU2QuaternionicUnitaryDet
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
namespace XuGap.ActualU2QuaternionicDetPositive
noncomputable section
open scoped Matrix BigOperators ComplexOrder
open ActualU2QuaternionicMatrixAlgebra ActualU2QuaternionicUnitaryDet
variable {r:ℕ}
theorem psd_det_nonnegative (A:QMat r) (h:A.PosSemidef):0≤A.det := by
  rw [h.isHermitian.det_eq_prod_eigenvalues]
  apply Finset.prod_nonneg
  intro i _
  rw [Complex.nonneg_iff]
  exact ⟨h.eigenvalues_nonneg i,rfl⟩
theorem quaternionic_det_nonnegative (A:QMat r) (h:qTransform A=A):0≤A.det := by
  by_cases hzero:A.det=0
  · rw [hzero]
  · let G:=Aᴴ*A
    have hG:G.PosSemidef:=Matrix.posSemidef_conjTranspose_mul_self A
    let S:=hG.sqrt
    have hS:S.PosSemidef:=hG.posSemidef_sqrt
    have hSS:S*S=G:=hG.sqrt_mul_self
    have hGq:qTransform G=G := by
      unfold G
      rw [qTransform_mul,qTransform_star,h]
    have hSq:qTransform S=S:=qTransform_sqrt G hG hGq
    have hGdet:G.det≠0 := by
      unfold G
      rw [Matrix.det_mul,Matrix.det_conjTranspose]
      exact mul_ne_zero (star_ne_zero.mpr hzero) hzero
    have hSd:S.det≠0 := by
      intro hz
      apply hGdet
      rw [←hSS,Matrix.det_mul,hz,zero_mul]
    have hSu:IsUnit S.det:=hSd.isUnit
    let U:=A*S⁻¹
    have hUS:U*S=A := by
      unfold U
      rw [mul_assoc,Matrix.nonsing_inv_mul S hSu,mul_one]
    have hUq:qTransform U=U := by
      have hh:=congrArg qTransform hUS
      rw [qTransform_mul,hSq,h] at hh
      have he:qTransform U*S=U*S:=hh.trans hUS.symm
      have hz:=congrArg (fun B:QMat r=>B*S⁻¹) he
      simpa only [mul_assoc,Matrix.mul_nonsing_inv S hSu,mul_one] using hz
    have hUu:Uᴴ*U=1 := by
      have hh:=congrArg (fun B:QMat r=>Bᴴ*B) hUS
      change (U*S)ᴴ*(U*S)=G at hh
      rw [Matrix.conjTranspose_mul,hS.isHermitian,←hSS] at hh
      have he:S*(Uᴴ*U)*S=S*S := by
        calc
          _ = (S*Uᴴ)*(U*S) := by noncomm_ring
          _ = _ := hh
      have hz:=congrArg (fun B:QMat r=>S⁻¹*B*S⁻¹) he
      calc
        Uᴴ*U = (S⁻¹*S)*(Uᴴ*U)*(S*S⁻¹) := by rw [Matrix.nonsing_inv_mul S hSu,Matrix.mul_nonsing_inv S hSu,one_mul,mul_one]
        _ = S⁻¹*(S*(Uᴴ*U)*S)*S⁻¹ := by noncomm_ring
        _ = S⁻¹*(S*S)*S⁻¹ := hz
        _ = 1 := by rw [←mul_assoc S⁻¹ S,Matrix.nonsing_inv_mul S hSu,one_mul,Matrix.mul_nonsing_inv S hSu]
    have hd:U.det=1:=quaternion_unitary_det_one U hUq hUu
    rw [←hUS,Matrix.det_mul,hd,one_mul]
    exact psd_det_nonnegative S hS
#print axioms psd_det_nonnegative
#print axioms quaternionic_det_nonnegative
end
end XuGap.ActualU2QuaternionicDetPositive
