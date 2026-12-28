import XuGap.ActualNativeHalfOverlapComparator
import XuGap.ActualNativeSignSchur
namespace XuGap.ActualNativeBandPerturb
noncomputable section
set_option maxHeartbeats 1500000
open scoped BigOperators Matrix
open XuGap.ActualNativeHalfOverlapComparator
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativePhysicalSignDefect
open XuGap.ActualNativePhysicalSignPath XuGap.ActualNativeSpinColorLift
open XuGap.ActualNativeQColor XuGap.ActualNativeTorusWeight
open XuGap.ActualNativePhysicalSignSize XuGap.ActualNativeBandSignHaar
open XuGap.ActualMagneticSignedPaths XuGap.ActualNativeSignSchur

theorem actualBand_sign_diff (n:ℕ) [NeZero n] (k:ℕ)
    (U V:ActualNativeTorusWeight.Site n → ActualMagneticSignedPaths.Step → ActualNativePhysicalSignPath.ColorMat)
    (hU:∀ x a,‖(colorLift (U x a):ActualNativeQColor.COp)‖  ≤  1)
    (hV:∀ x a,‖(colorLift (V x a):ActualNativeQColor.COp)‖  ≤  1):
    actualSignMatrix n k U-actualSignMatrix n k V=
      gammaMatrix n*((2:ℂ) • (bandMatrix n k U-bandMatrix n k V)):=by
  rw [actualSignMatrix_band n k U hU,actualSignMatrix_band n k V hV,←mul_sub,smul_sub]
  congr 1
  abel

theorem actualBand_sign_diff_entry (n:ℕ) [NeZero n] (k:ℕ)
    (U V:ActualNativeTorusWeight.Site n → ActualMagneticSignedPaths.Step → ActualNativePhysicalSignPath.ColorMat)
    (hU:∀ x a,‖(colorLift (U x a):ActualNativeQColor.COp)‖  ≤  1)
    (hV:∀ x a,‖(colorLift (V x a):ActualNativeQColor.COp)‖  ≤  1)
    (i j:FullIndex n):
    ‖(actualSignMatrix n k U-actualSignMatrix n k V) i j‖=
      2*‖(bandMatrix n k U-bandMatrix n k V) i j‖:=by
  rw [actualBand_sign_diff n k U V hU hV,gammaMatrix,Matrix.diagonal_mul,norm_mul,gammaSign_norm,one_mul]
  rw [Matrix.smul_apply,smul_eq_mul,norm_mul]
  norm_num


end
end XuGap.ActualNativeBandPerturb
#print axioms XuGap.ActualNativeBandPerturb.actualBand_sign_diff
#print axioms XuGap.ActualNativeBandPerturb.actualBand_sign_diff_entry
