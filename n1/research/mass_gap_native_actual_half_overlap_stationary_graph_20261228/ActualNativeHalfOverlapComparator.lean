import XuGap.ActualNativePhysicalSignComparator
import XuGap.ActualNativePhysicalSignMatrix
import XuGap.ActualNativeSpectralProjection
namespace XuGap.ActualNativeHalfOverlapComparator
noncomputable section
open scoped BigOperators Matrix
open XuGap.ActualNativePhysicalSignComparator XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativePhysicalSignDefect
open XuGap.ActualNativeSpectralProjection XuGap.ActualNativeBandInvolution
open XuGap.ActualNativeColorMatrix XuGap.ActualNativeQColor XuGap.ActualNativeSpinColorLift XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativeTorusWeight XuGap.ActualMagneticSignedPaths

def gammaSign (i:Fin 4):ℂ:=if i=0 ∨ i=3 then -1 else 1
theorem gammaSign_sq (i:Fin 4):gammaSign i*gammaSign i=1:=by unfold gammaSign;split <;> norm_num
theorem gammaSign_norm (i:Fin 4):‖gammaSign i‖=1:=by unfold gammaSign;split <;> norm_num
theorem gammaColor_entry (u:SC) (a:CIndex):
    gammaColor u a.1 a.2=gammaSign a.2*u a.1 a.2:=by
  unfold gammaColor
  rw [spinLift_apply,gamma5_explicit]
  rcases a with ⟨i,j⟩
  fin_cases j
  · change -u i 0=gammaSign 0*u i 0
    norm_num [gammaSign]
  · change u i 1=gammaSign 1*u i 1
    norm_num [gammaSign,show (1:Fin 4)≠3 by decide]
  · change u i 2=gammaSign 2*u i 2
    norm_num [gammaSign,show (2:Fin 4)≠0 by decide,show (2:Fin 4)≠3 by decide]
  · change -u i 3=gammaSign 3*u i 3
    norm_num [gammaSign]

def gammaMatrix (n:ℕ) [NeZero n]:Matrix (FullIndex n) (FullIndex n) ℂ:=
  Matrix.diagonal (fun a=>gammaSign a.2.2)
theorem gammaMatrix_sq (n:ℕ) [NeZero n]:gammaMatrix n*gammaMatrix n=1:=by
  unfold gammaMatrix
  rw [Matrix.diagonal_mul_diagonal,←Matrix.diagonal_one]
  exact congrArg Matrix.diagonal (funext fun a=>gammaSign_sq a.2.2)

def bandMatrix (n:ℕ) [NeZero n] (k:ℕ) (U:Site n → Step → ColorMat):
    Matrix (FullIndex n) (FullIndex n) ℂ:=flatten (physicalBandKernel n k U)

theorem actualSignMatrix_band (n:ℕ) [NeZero n] (k:ℕ)
    (U:Site n → Step → ColorMat) (hU:∀ x a,‖(colorLift (U x a):COp)‖≤1):
    actualSignMatrix n k U=gammaMatrix n*((2:ℂ) • bandMatrix n k U-1):=by
  ext a b
  rw [gammaMatrix,Matrix.diagonal_mul]
  change colorEntry (physicalSignKernel n k U a.1 b.1) a.2 b.2 = _
  rw [physicalSignKernel_comparator n k U hU]
  simp only [colorEntry,colorBasis_inner,ContinuousLinearMap.mul_apply]
  change gammaColor (((2:ℂ) • physicalBandKernel n k U a.1 b.1-(if a.1=b.1 then 1 else 0)) (colorBasis b.2)) a.2.1 a.2.2 = _
  rw [gammaColor_entry]
  congr 1
  have hone:=congrArg (fun A:Matrix (FullIndex n) (FullIndex n) ℂ=>A a b) (flatten_one (n:=n))
  change colorEntry (if a.1=b.1 then 1 else 0) a.2 b.2=(1:Matrix (FullIndex n) (FullIndex n) ℂ) a b at hone
  simp only [colorEntry,colorBasis_inner] at hone
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,Matrix.sub_apply,Matrix.smul_apply]
  rw [hone]
  have hb : bandMatrix n k U a b=(physicalBandKernel n k U a.1 b.1) (colorBasis b.2) a.2.1 a.2.2 := by
    change colorEntry (physicalBandKernel n k U a.1 b.1) a.2 b.2 = _
    unfold colorEntry
    exact colorBasis_inner _ _
  rw [hb]

def halfOverlapMatrix (n:ℕ) [NeZero n] (T:Matrix (FullIndex n) (FullIndex n) ℂ):
    Matrix (FullIndex n) (FullIndex n) ℂ:=(1/2:ℂ) • (1+gammaMatrix n*T)

theorem halfOverlap_difference (n:ℕ) [NeZero n] (k:ℕ)
    (U:Site n → Step → ColorMat) (hU:∀ x a,‖(colorLift (U x a):COp)‖≤1)
    (T:Matrix (FullIndex n) (FullIndex n) ℂ):
    halfOverlapMatrix n T-bandMatrix n k U=(1/2:ℂ) • (gammaMatrix n*(T-actualSignMatrix n k U)):=by
  let G:=gammaMatrix n
  let D:=bandMatrix n k U
  let S:=actualSignMatrix n k U
  have hG:G*G=1:=gammaMatrix_sq n
  have hS:S=G*((2:ℂ) • D-1):=actualSignMatrix_band n k U hU
  have hGS:G*S=(2:ℂ) • D-1:=by rw [hS,←mul_assoc,hG,one_mul]
  change (1/2:ℂ) • (1+G*T)-D=(1/2:ℂ) • (G*(T-S))
  rw [mul_sub,hGS]
  module

theorem halfOverlap_difference_entry_norm (n:ℕ) [NeZero n] (k:ℕ)
    (U:Site n → Step → ColorMat) (hU:∀ x a,‖(colorLift (U x a):COp)‖≤1)
    (T:Matrix (FullIndex n) (FullIndex n) ℂ) (a b:FullIndex n):
    ‖(halfOverlapMatrix n T-bandMatrix n k U) a b‖=(1/2:ℝ)*‖(T-actualSignMatrix n k U) a b‖:=by
  rw [halfOverlap_difference n k U hU]
  simp only [Matrix.smul_apply,gammaMatrix,Matrix.diagonal_mul,norm_smul,norm_mul,gammaSign_norm,one_mul]
  norm_num

end
end XuGap.ActualNativeHalfOverlapComparator
#print axioms XuGap.ActualNativeHalfOverlapComparator.gammaSign_sq
#print axioms XuGap.ActualNativeHalfOverlapComparator.gammaSign_norm
#print axioms XuGap.ActualNativeHalfOverlapComparator.gammaColor_entry
#print axioms XuGap.ActualNativeHalfOverlapComparator.gammaMatrix_sq
#print axioms XuGap.ActualNativeHalfOverlapComparator.actualSignMatrix_band
#print axioms XuGap.ActualNativeHalfOverlapComparator.halfOverlap_difference
#print axioms XuGap.ActualNativeHalfOverlapComparator.halfOverlap_difference_entry_norm
