import XuGap.NativeGWMatrixReflection947
import XuGap.ActualNativeOccupiedComparison
namespace XuGap.NativeGWOCCBinding947
noncomputable section
set_option maxHeartbeats 1500000
open scoped Matrix InnerProductSpace
open XuGap.NativeGWMatrixProjection947 XuGap.NativeGWMatrixReflection947 XuGap.NativeGWIndex947
open XuGap.ActualNativeOccupiedComparison XuGap.ActualNativeHalfOverlapComparator XuGap.ActualNativePhysicalSignMatrix

theorem gammaSign_star (i:Fin 4):star (gammaSign i)=gammaSign i:=by
  unfold gammaSign
  split <;> norm_num [Complex.star_def]
theorem gammaMatrix_star (n:ℕ) [NeZero n]:star (gammaMatrix n)=gammaMatrix n:=by
  change (gammaMatrix n).IsHermitian
  unfold gammaMatrix
  apply Matrix.isHermitian_diagonal_of_self_adjoint
  change star (fun a:FullIndex n=>gammaSign a.2.2)=(fun a:FullIndex n=>gammaSign a.2.2)
  funext a
  exact gammaSign_star a.2.2

abbrev plusMatrix (n:ℕ) [NeZero n]:Matrix (FullIndex n) (FullIndex n) ℂ:=positiveMatrix (gammaMatrix n)
abbrev actualPlus (n:ℕ) [NeZero n]:Submodule ℂ (Euc (FullIndex n)):=plusRange (gammaMatrix n)
abbrev actualOcc {n:ℕ} [NeZero n] (F:Matrix (FullIndex n) (FullIndex n) ℂ):Submodule ℂ (Euc (FullIndex n)):=matrixRange F

theorem plusMatrix_hermitian (n:ℕ) [NeZero n]:(plusMatrix n).IsHermitian:=
  positiveMatrix_hermitian _ (gammaMatrix_star n)
theorem plusMatrix_idem (n:ℕ) [NeZero n]:plusMatrix n*plusMatrix n=plusMatrix n:=
  positiveMatrix_idem _ (gammaMatrix_sq n)
theorem plusMatrix_reflection (n:ℕ) [NeZero n]:(2:ℂ) • plusMatrix n-1=gammaMatrix n:=
  positiveMatrix_reflection _
theorem actualPlus_reflection (n:ℕ) [NeZero n] (x:Euc (FullIndex n)):
    (actualPlus n).reflection x=Matrix.toEuclideanLin (gammaMatrix n) x:=
  plusRange_reflection _ (gammaMatrix_star n) (gammaMatrix_sq n) x
theorem actualPlus_mem_iff (n:ℕ) [NeZero n] (x:Euc (FullIndex n)):
    x∈actualPlus n ↔ Matrix.toEuclideanLin (gammaMatrix n) x=x:=
  plusRange_mem_iff _ (gammaMatrix_star n) (gammaMatrix_sq n) x
theorem actualMinus_mem_iff (n:ℕ) [NeZero n] (x:Euc (FullIndex n)):
    x∈(actualPlus n)ᗮ ↔ Matrix.toEuclideanLin (gammaMatrix n) x= -x:=
  minusRange_mem_iff _ (gammaMatrix_star n) (gammaMatrix_sq n) x
theorem nativeOccupied_half_eq (n:ℕ) [NeZero n] (F:Matrix (FullIndex n) (FullIndex n) ℂ)
    (hF:F.IsHermitian) (hFF:F*F=F) (x:Euc (FullIndex n)):
    Matrix.toEuclideanLin (occupiedHalfOverlap n F) x=nativeHalf (actualPlus n) (actualOcc F) x:=
  matrixHalf_eq (gammaMatrix n) F (gammaMatrix_star n) (gammaMatrix_sq n) hF hFF x

end
end XuGap.NativeGWOCCBinding947
#print axioms XuGap.NativeGWOCCBinding947.gammaSign_star
#print axioms XuGap.NativeGWOCCBinding947.gammaMatrix_star
#print axioms XuGap.NativeGWOCCBinding947.plusMatrix_hermitian
#print axioms XuGap.NativeGWOCCBinding947.plusMatrix_idem
#print axioms XuGap.NativeGWOCCBinding947.plusMatrix_reflection
#print axioms XuGap.NativeGWOCCBinding947.actualPlus_reflection
#print axioms XuGap.NativeGWOCCBinding947.actualPlus_mem_iff
#print axioms XuGap.NativeGWOCCBinding947.actualMinus_mem_iff
#print axioms XuGap.NativeGWOCCBinding947.nativeOccupied_half_eq
