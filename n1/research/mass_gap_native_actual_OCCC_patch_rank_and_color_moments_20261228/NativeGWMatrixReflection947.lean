import XuGap.NativeGWMatrixProjection947
namespace XuGap.NativeGWMatrixReflection947
noncomputable section
open scoped Matrix InnerProductSpace
open XuGap.NativeGWMatrixProjection947 XuGap.NativeGWIndex947
variable {I:Type*} [Fintype I] [DecidableEq I]

def positiveMatrix (G:Matrix I I ℂ):Matrix I I ℂ:=(1/2:ℂ) • (1+G)

theorem positiveMatrix_hermitian (G:Matrix I I ℂ) (hG:G.IsHermitian):
    (positiveMatrix G).IsHermitian:=by
  change star (positiveMatrix G)=positiveMatrix G
  change star G=G at hG
  unfold positiveMatrix
  rw [star_smul,star_add,star_one,hG]
  norm_num [Complex.star_def]

theorem positiveMatrix_idem (G:Matrix I I ℂ) (hG:G*G=1):
    positiveMatrix G*positiveMatrix G=positiveMatrix G:=by
  unfold positiveMatrix
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,add_mul,mul_add,mul_add,one_mul,one_mul,mul_one,hG]
  norm_num
  module

omit [Fintype I] in
theorem positiveMatrix_reflection (G:Matrix I I ℂ):(2:ℂ) • positiveMatrix G-1=G:=by
  unfold positiveMatrix
  rw [smul_smul]
  norm_num

abbrev plusRange (G:Matrix I I ℂ):Submodule ℂ (Euc I):=matrixRange (positiveMatrix G)

theorem plusRange_reflection (G:Matrix I I ℂ) (hG:G.IsHermitian) (hGG:G*G=1) (x:Euc I):
    (plusRange G).reflection x=Matrix.toEuclideanLin G x:=by
  rw [matrixRange_reflection _ (positiveMatrix_hermitian G hG) (positiveMatrix_idem G hGG),positiveMatrix_reflection]

theorem plusRange_mem_iff (G:Matrix I I ℂ) (hG:G.IsHermitian) (hGG:G*G=1) (x:Euc I):
    x∈plusRange G ↔ Matrix.toEuclideanLin G x=x:=by
  rw [←(plusRange G).reflection_eq_self_iff x,plusRange_reflection G hG hGG]

theorem minusRange_mem_iff (G:Matrix I I ℂ) (hG:G.IsHermitian) (hGG:G*G=1) (x:Euc I):
    x∈(plusRange G)ᗮ ↔ Matrix.toEuclideanLin G x= -x:=by
  rw [←reflection_neg_iff (plusRange G) x,plusRange_reflection G hG hGG]

theorem matrixHalf_eq (G F:Matrix I I ℂ) (hG:G.IsHermitian) (hGG:G*G=1)
    (hF:F.IsHermitian) (hFF:F*F=F) (x:Euc I):
    Matrix.toEuclideanLin ((1/2:ℂ) • (1+G*((2:ℂ) • F-1))) x=nativeHalf (plusRange G) (matrixRange F) x:=by
  unfold nativeHalf
  rw [map_smul,map_add,LinearMap.smul_apply,LinearMap.add_apply,euc_one,euc_mul]
  change (1/2:ℂ) • (x+Matrix.toEuclideanLin G (Matrix.toEuclideanLin ((2:ℂ) • F-1) x))=
    (1/2:ℂ) • (x+(plusRange G).reflection ((matrixRange F).reflection x))
  rw [plusRange_reflection G hG hGG,matrixRange_reflection F hF hFF]

end
end XuGap.NativeGWMatrixReflection947
#print axioms XuGap.NativeGWMatrixReflection947.positiveMatrix_hermitian
#print axioms XuGap.NativeGWMatrixReflection947.positiveMatrix_idem
#print axioms XuGap.NativeGWMatrixReflection947.positiveMatrix_reflection
#print axioms XuGap.NativeGWMatrixReflection947.plusRange_reflection
#print axioms XuGap.NativeGWMatrixReflection947.plusRange_mem_iff
#print axioms XuGap.NativeGWMatrixReflection947.minusRange_mem_iff
#print axioms XuGap.NativeGWMatrixReflection947.matrixHalf_eq
