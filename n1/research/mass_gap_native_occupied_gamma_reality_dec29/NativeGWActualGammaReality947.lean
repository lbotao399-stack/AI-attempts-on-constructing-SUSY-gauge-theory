import XuGap.NativeGWGammaMatrixReality947
import XuGap.ActualNativeOccupiedComparison
namespace XuGap.NativeGWActualGammaReality947
noncomputable section
set_option maxHeartbeats 1500000
open scoped BigOperators Matrix InnerProductSpace
open XuGap.ActualNativeQuaternionicMatrix XuGap.ActualNativePhysicalSignJ
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativeHalfOverlapComparator
open XuGap.ActualNativeOccupiedComparison XuGap.ActualNativeBandSpinReality

theorem actualOccupied_jReal (n:ℕ) [NeZero n]
    (F:Matrix (FullIndex n) (FullIndex n) ℂ) (hF:jReal (jMatrix n) F):
    jReal (jMatrix n) (occupiedHalfOverlap n F):=by
  unfold occupiedHalfOverlap halfOverlapMatrix
  have h1:(2:ℂ)=((2:ℝ):ℂ):=by norm_num
  have h2:(1/2:ℂ)=((1/2:ℝ):ℂ):=by norm_num
  rw [h2,h1]
  exact jReal_real_smul _ _ (1/2)
    (jReal_add _ 1 _ (jReal_one _) (jReal_mul _ _ _ (actualGamma_jReal n)
      (jReal_sub _ _ 1 (jReal_real_smul _ _ 2 hF) (jReal_one _))))

end
end XuGap.NativeGWActualGammaReality947
#print axioms XuGap.NativeGWActualGammaReality947.actualOccupied_jReal
