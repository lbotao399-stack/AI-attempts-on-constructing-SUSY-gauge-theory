import XuGap.NativeGWMatrixProjection947
import XuGap.ActualNativeOccupiedComparison
import XuGap.ActualNativeBandPatchEnergy
import XuGap.ActualNativePatchEnergy
namespace XuGap.NativeGWPatchRank947
noncomputable section
open scoped Matrix InnerProductSpace BigOperators
open XuGap.NativeGWMatrixProjection947
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativeHalfOverlapComparator XuGap.ActualNativeOccupiedComparison
open XuGap.ActualNativeTorusWeight XuGap.ActualMagneticSignedPaths XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativeSpinColorLift XuGap.ActualNativeQColor XuGap.ActualNativePhysicalSignDefect
open XuGap.ActualNativeBandPatchEnergy XuGap.ActualNativePatchEnergy

theorem actual_patch_compare (n:ℕ) [NeZero n] (k:ℕ)
    (U V:ActualNativeTorusWeight.Site n→ActualMagneticSignedPaths.Step→ActualNativePhysicalSignPath.ColorMat)
    (hU:∀ x a,‖(colorLift (U x a):ActualNativeQColor.COp)‖≤1)
    (hV:∀ x a,‖(colorLift (V x a):ActualNativeQColor.COp)‖≤1)
    (hstarU:∀ x a,star (colorLift (U x a):ActualNativeQColor.COp)=colorLift (U (torusShift n x (stepVector a)) (opposite a)))
    (hstarV:∀ x a,star (colorLift (V x a):ActualNativeQColor.COp)=colorLift (V (torusShift n x (stepVector a)) (opposite a)))
    (F:Matrix (FullIndex n) (FullIndex n) ℂ) (d ε:ℝ) (hd:0≤d) (hε:0≤ε)
    (hUV:∀ x a,‖(colorLift (U x a):ActualNativeQColor.COp)-colorLift (V x a)‖≤ε)
    (hOcc:∀ v:FullIndex n→ℂ,∑ i,‖(occupiedHalfOverlap n F-bandMatrix n k U).mulVec v i‖^2≤d^2*∑ i,‖v i‖^2)
    (v:FullIndex n→ℂ):
    ∑ i,‖(occupiedHalfOverlap n F-bandMatrix n k V).mulVec v i‖^2≤
      (d+6*ε*nativeMoment 1)^2*∑ i,‖v i‖^2:=by
  exact matrix_energy_triangle _ _ _ d (6*ε*nativeMoment 1) hd (mul_nonneg (by positivity) (nativeMoment_nonneg 1)) v
    (hOcc v) (actualBand_perturb_energy n k U V hU hV hstarU hstarV ε hε hUV v)

theorem matrix_raw_energy_norm {I:Type*} [Fintype I] [DecidableEq I] (A B:Matrix I I ℂ) (d:ℝ) (hd:0≤d)
    (h:∀ v:I→ℂ,∑ i,‖(A-B).mulVec v i‖^2≤d^2*∑ i,‖v i‖^2) (x:Euc I):
    ‖Matrix.toEuclideanLin A x-Matrix.toEuclideanLin B x‖≤d*‖x‖:=by
  have he:=h ((WithLp.equiv 2 (I→ℂ)) x)
  have hs:‖Matrix.toEuclideanLin (A-B) x‖^2≤d^2*‖x‖^2:=by
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    exact he
  rw [map_sub,LinearMap.sub_apply] at hs
  have hn:0≤d*‖x‖:=by positivity
  exact (sq_le_sq₀ (norm_nonneg _) hn).mp (by simpa [mul_pow] using hs)


end
end XuGap.NativeGWPatchRank947
#print axioms XuGap.NativeGWPatchRank947.actual_patch_compare
#print axioms XuGap.NativeGWPatchRank947.matrix_raw_energy_norm
