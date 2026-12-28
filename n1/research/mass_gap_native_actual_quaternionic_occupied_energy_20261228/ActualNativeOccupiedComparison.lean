import XuGap.ActualNativeHalfOverlapComparator
namespace XuGap.ActualNativeOccupiedComparison
noncomputable section
set_option maxHeartbeats 1000000
open scoped BigOperators Matrix
open XuGap.ActualNativeHalfOverlapComparator
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativePhysicalSignDefect XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativeSpectralProjection
open XuGap.ActualNativeQColor XuGap.ActualNativeSpinColorLift XuGap.ActualNativeTorusWeight
open XuGap.ActualNativeBandSignHaar XuGap.ActualNativeHaarWeights XuGap.ActualMagneticSignedPaths

def occupiedHalfOverlap (n:ℕ) [NeZero n] (F:Matrix (FullIndex n) (FullIndex n) ℂ):
    Matrix (FullIndex n) (FullIndex n) ℂ:=halfOverlapMatrix n ((2:ℂ) • F-1)

theorem occupiedHalfOverlap_diff (n:ℕ) [NeZero n] (F H:Matrix (FullIndex n) (FullIndex n) ℂ):
    occupiedHalfOverlap n F-occupiedHalfOverlap n H=gammaMatrix n*(F-H):=by
  ext i j
  simp only [occupiedHalfOverlap,halfOverlapMatrix,gammaMatrix,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.diagonal_mul,smul_eq_mul]
  ring

theorem occupiedHalfOverlap_diff_norm (n:ℕ) [NeZero n] (F H:Matrix (FullIndex n) (FullIndex n) ℂ) (i j:FullIndex n):
    ‖(occupiedHalfOverlap n F-occupiedHalfOverlap n H) i j‖=‖(F-H) i j‖:=by
  rw [occupiedHalfOverlap_diff]
  simp [gammaMatrix,Matrix.diagonal_mul,norm_mul,gammaSign_norm]

theorem occupiedHalfOverlap_positive (n:ℕ) [NeZero n] (S:Matrix (FullIndex n) (FullIndex n) ℂ) (hS:S.IsHermitian):
    occupiedHalfOverlap n (positiveProjection S hS)=halfOverlapMatrix n (spectralSign S hS):=by
  unfold occupiedHalfOverlap positiveProjection
  rw [smul_smul,show (2:ℂ)*(1/2)=1 by norm_num,one_smul]
  apply congrArg (halfOverlapMatrix n)
  abel



end
end XuGap.ActualNativeOccupiedComparison
#print axioms XuGap.ActualNativeOccupiedComparison.occupiedHalfOverlap_diff
#print axioms XuGap.ActualNativeOccupiedComparison.occupiedHalfOverlap_diff_norm
#print axioms XuGap.ActualNativeOccupiedComparison.occupiedHalfOverlap_positive
