import XuGap.NativeGWIndex947
import Mathlib.LinearAlgebra.Matrix.Hermitian
namespace XuGap.NativeGWMatrixProjection947
noncomputable section
open scoped Matrix InnerProductSpace
open XuGap.NativeGWIndex947
variable {I:Type*} [Fintype I] [DecidableEq I]
abbrev Euc (I:Type*) [Fintype I]:=EuclideanSpace ℂ I

theorem euc_mul (A B:Matrix I I ℂ) (x:Euc I):
    Matrix.toEuclideanLin (A*B) x=Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x):=by
  ext i
  simp only [Matrix.toEuclideanLin_apply]
  change ((A*B)*ᵥ (fun j=>x j)) i=(A*ᵥ (B*ᵥ fun j=>x j)) i
  rw [Matrix.mulVec_mulVec]

theorem euc_one (x:Euc I):Matrix.toEuclideanLin (1:Matrix I I ℂ) x=x:=by
  ext i
  rw [Matrix.toEuclideanLin_apply]
  change ((1:Matrix I I ℂ)*ᵥ fun j=>x j) i=x i
  simp

def matrixRange (A:Matrix I I ℂ):Submodule ℂ (Euc I):=LinearMap.range (Matrix.toEuclideanLin A)

theorem matrixRange_projection (A:Matrix I I ℂ) (hA:A.IsHermitian) (hAA:A*A=A) (x:Euc I):
    ((matrixRange A).orthogonalProjection x:Euc I)=Matrix.toEuclideanLin A x:=by
  let L:=Matrix.toEuclideanLin A
  have hSym:L.IsSymmetric:=(Matrix.isHermitian_iff_isSymmetric).mp hA
  have hIdem (v:Euc I):L (L v)=L v:=by
    change Matrix.toEuclideanLin A (Matrix.toEuclideanLin A v)=_
    change Matrix.toEuclideanLin A (Matrix.toEuclideanLin A v)=Matrix.toEuclideanLin A v
    rw [←euc_mul,hAA]
  apply (matrixRange A).eq_orthogonalProjection_of_mem_orthogonal
  · exact ⟨x,rfl⟩
  · apply ((matrixRange A).mem_orthogonal _).mpr
    intro y hy
    obtain ⟨v,rfl⟩:=hy
    change ⟪L v,x-L x⟫_ℂ=0
    rw [inner_sub_right,←hSym (L v) x,hIdem,sub_self]

theorem matrixRange_reflection (A:Matrix I I ℂ) (hA:A.IsHermitian) (hAA:A*A=A) (x:Euc I):
    (matrixRange A).reflection x=Matrix.toEuclideanLin ((2:ℂ) • A-1) x:=by
  rw [Submodule.reflection_apply,matrixRange_projection A hA hAA,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,euc_one]
  module

end
end XuGap.NativeGWMatrixProjection947
#print axioms XuGap.NativeGWMatrixProjection947.euc_mul
#print axioms XuGap.NativeGWMatrixProjection947.euc_one
#print axioms XuGap.NativeGWMatrixProjection947.matrixRange_projection
#print axioms XuGap.NativeGWMatrixProjection947.matrixRange_reflection