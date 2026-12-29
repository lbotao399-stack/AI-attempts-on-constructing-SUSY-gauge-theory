import XuGap.OriginalMarkedCovarianceCap944

/-! November (10.20)--(10.23): exact common selected window R,
E=A R-I, covariance C=(R+R*)/2, actual mean -R*j. The full
inverse estimates only these original quantities. -/
namespace XuGap
open Matrix
open scoped Matrix
noncomputable section
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

theorem originalSelectedRestore944 (A R:Matrix ι ι ℝ) (hA:A.PosDef) :
    R-A⁻¹=A⁻¹*(A*R-1) := by
  rw [Matrix.mul_sub,←mul_assoc,Matrix.nonsing_inv_mul A hA.det_pos.ne'.isUnit,
    Matrix.one_mul,Matrix.mul_one]

theorem originalSelectedSymCovariance944 (A R:Matrix ι ι ℝ) (hA:A.PosDef) :
    (1/2:ℝ) • (R+Rᴴ)-A⁻¹ =
      (1/2:ℝ) • (A⁻¹*(A*R-1)+(A*R-1)ᴴ*A⁻¹) := by
  have h:=originalSelectedRestore944 A R hA
  have hb:(A⁻¹)ᴴ=A⁻¹:=hA.inv.1
  rw [←h]
  have ht:=congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,hb] at ht
  have ht':(A*R-1)ᴴ*A⁻¹=Rᴴ-A⁻¹:=ht.symm
  rw [ht']
  module

theorem originalSelectedActualMeanMatrix944 (A R:Matrix ι ι ℝ) (hA:A.PosDef) :
    -(A*Rᴴ)+1 = -(A*(A*R-1)ᴴ*A⁻¹) := by
  have h:=congrArg Matrix.conjTranspose (originalSelectedRestore944 A R hA)
  have hb:(A⁻¹)ᴴ=A⁻¹:=hA.inv.1
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,hb] at h
  rw [mul_assoc A (A*R-1)ᴴ A⁻¹,←h,Matrix.mul_sub,Matrix.mul_nonsing_inv A hA.det_pos.ne'.isUnit]
  abel

theorem originalSelectedActualMean944 (A R:Matrix ι ι ℝ) (hA:A.PosDef) (j:ι→ℝ) :
    A*ᵥ (-(Rᴴ*ᵥ j))+j = -(A*(A*R-1)ᴴ*A⁻¹)*ᵥ j := by
  rw [←originalSelectedActualMeanMatrix944 A R hA,
    Matrix.add_mulVec,Matrix.neg_mulVec,Matrix.one_mulVec,Matrix.mulVec_neg,Matrix.mulVec_mulVec]

#print axioms originalSelectedRestore944
#print axioms originalSelectedSymCovariance944
#print axioms originalSelectedActualMeanMatrix944
#print axioms originalSelectedActualMean944
end
end XuGap
