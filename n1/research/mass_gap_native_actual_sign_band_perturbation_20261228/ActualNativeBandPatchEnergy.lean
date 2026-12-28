import XuGap.ActualNativeSignPerturb
import XuGap.ActualNativeBandPerturb
import XuGap.ActualNativeHalfOverlapComparator
import XuGap.ActualNativeSignSchur
namespace XuGap.ActualNativeBandPatchEnergy
noncomputable section
set_option maxHeartbeats 1500000
open scoped BigOperators Matrix
open XuGap.ActualNativeBandPerturb XuGap.ActualNativeSignPerturb XuGap.ActualNativeHalfOverlapComparator
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativePhysicalSignDefect
open XuGap.ActualNativePhysicalSignPath XuGap.ActualNativeSpinColorLift
open XuGap.ActualNativeQColor XuGap.ActualNativeTorusWeight
open XuGap.ActualNativePhysicalSignSize XuGap.ActualNativeBandSignHaar
open XuGap.ActualMagneticSignedPaths XuGap.ActualNativeSignSchur

theorem actualBand_perturb_energy (n:ℕ) [NeZero n] (k:ℕ)
    (U V:ActualNativeTorusWeight.Site n → ActualMagneticSignedPaths.Step → ActualNativePhysicalSignPath.ColorMat)
    (hU:∀ x a,‖(colorLift (U x a):ActualNativeQColor.COp)‖  ≤  1)
    (hV:∀ x a,‖(colorLift (V x a):ActualNativeQColor.COp)‖  ≤  1)
    (hstarU:∀ x a,star (colorLift (U x a):ActualNativeQColor.COp)=colorLift (U (torusShift n x (stepVector a)) (opposite a)))
    (hstarV:∀ x a,star (colorLift (V x a):ActualNativeQColor.COp)=colorLift (V (torusShift n x (stepVector a)) (opposite a)))
    (ε:ℝ) (hε:0  ≤  ε)
    (hUV:∀ x a,‖(colorLift (U x a):ActualNativeQColor.COp)-colorLift (V x a)‖  ≤  ε)
    (v:FullIndex n→ℂ):
    ∑ i,‖(bandMatrix n k U-bandMatrix n k V).mulVec v i‖^2 ≤ 
      (6*ε*nativeMoment 1)^2*∑ i,‖v i‖^2:=by
  let D:=bandMatrix n k U-bandMatrix n k V
  have hS:=actualSignMatrix_perturb n k U V hU hV hstarU hstarV ε hε hUV
  have hr (i:FullIndex n):∑ j,fullWeight n i j*‖D i j‖  ≤  6*ε*nativeMoment 1:=by
    have hh:=hS.1 i
    simp_rw [actualBand_sign_diff_entry n k U V hU hV] at hh
    have he:(∑ j:FullIndex n,fullWeight n i j*(2*‖D i j‖))=2*∑ j,fullWeight n i j*‖D i j‖:=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    change (∑ j:FullIndex n,fullWeight n i j*(2*‖D i j‖))  ≤  _ at hh
    rw [he] at hh
    linarith
  have hc (j:FullIndex n):∑ i,fullWeight n i j*‖D i j‖  ≤  6*ε*nativeMoment 1:=by
    have hh:=hS.2 j
    simp_rw [actualBand_sign_diff_entry n k U V hU hV] at hh
    have he:(∑ i:FullIndex n,fullWeight n i j*(2*‖D i j‖))=2*∑ i,fullWeight n i j*‖D i j‖:=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    change (∑ i:FullIndex n,fullWeight n i j*(2*‖D i j‖))  ≤  _ at hh
    rw [he] at hh
    linarith
  exact weighted_matrix_schur_energy D (fullWeight n) (fun i j=>torusWeight_ge n nativeRate nativeRate_nonneg i.1 j.1)
    v _ (mul_nonneg (by positivity) (nativeMoment_nonneg 1)) hr hc

end
end XuGap.ActualNativeBandPatchEnergy
#print axioms XuGap.ActualNativeBandPatchEnergy.actualBand_perturb_energy