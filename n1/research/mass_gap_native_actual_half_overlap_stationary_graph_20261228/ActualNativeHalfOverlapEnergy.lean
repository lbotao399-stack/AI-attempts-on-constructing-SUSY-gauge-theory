import XuGap.ActualNativeHalfOverlapComparator
import XuGap.ActualNativeSignSchur
namespace XuGap.ActualNativeHalfOverlapEnergy
noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualNativeHalfOverlapComparator XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativePhysicalSignDefect
open XuGap.ActualNativeSpectralProjection XuGap.ActualNativeQColor XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativeSpinColorLift XuGap.ActualNativeTorusWeight XuGap.ActualNativeBandSignHaar
open XuGap.ActualNativeHaarWeights XuGap.ActualMagneticSignedPaths XuGap.ActualNativeSignSchur

theorem halfOverlap_weighted_error (n:ℕ) [NeZero n] (k:ℕ)
    (U:Site n → Step → ColorMat) (δ:ℝ) (hδ:0≤δ)
    (hU:∀ x a,‖(colorLift (U x a):COp)‖≤1)
    (hstar:∀ x a,star (colorLift (U x a):COp)=colorLift (U (torusShift n x (stepVector a)) (opposite a)))
    (hconcat:∀ (x:Site n) (r s:HIndex),
      ‖physicalOrderTransport n U x r*physicalOrderTransport n U (torusShift n x r) s-
        physicalOrderTransport n U x (r+s)‖≤(2*δ)*(indexLength r+indexLength s)^2)
    (hq:96*δ*nativeMoment 2*nativeMoment 0<1):
    let T:=spectralSign (actualSignMatrix n k U) (actualSignMatrix_hermitian n k U hU hstar)
    let q:=96*δ*nativeMoment 2*nativeMoment 0
    let E:=halfOverlapMatrix n T-bandMatrix n k U
    (∀ i,∑ j,fullWeight n i j*‖E i j‖≤6*nativeMoment 0*(q/(1-q)))∧
    (∀ j,∑ i,fullWeight n i j*‖E i j‖≤6*nativeMoment 0*(q/(1-q))):=by
  let S:=actualSignMatrix n k U
  let hS:=actualSignMatrix_hermitian n k U hU hstar
  let T:=spectralSign S hS
  let q:=96*δ*nativeMoment 2*nativeMoment 0
  let E:=halfOverlapMatrix n T-bandMatrix n k U
  have h:=actualSignMatrix_spectral_error n k U δ hδ hU hconcat hstar hq
  change (∀ i,∑ j,fullWeight n i j*‖(T-S) i j‖≤12*nativeMoment 0*(q/(1-q)))∧
    (∀ j,∑ i,fullWeight n i j*‖(T-S) i j‖≤12*nativeMoment 0*(q/(1-q))) at h
  have hd (a b:FullIndex n):‖E a b‖=(1/2:ℝ)*‖(T-S) a b‖:=halfOverlap_difference_entry_norm n k U hU T a b
  change (∀ i,∑ j,fullWeight n i j*‖E i j‖≤6*nativeMoment 0*(q/(1-q)))∧
    (∀ j,∑ i,fullWeight n i j*‖E i j‖≤6*nativeMoment 0*(q/(1-q)))
  constructor
  · intro i
    simp only [hd]
    calc
      _=(1/2:ℝ)*∑ j,fullWeight n i j*‖(T-S) i j‖:=by rw [Finset.mul_sum]; apply Finset.sum_congr rfl;intro j hj;ring
      _≤_:= (mul_le_mul_of_nonneg_left (h.1 i) (by norm_num)).trans_eq (by ring)
  · intro j
    simp only [hd]
    calc
      _=(1/2:ℝ)*∑ i,fullWeight n i j*‖(T-S) i j‖:=by rw [Finset.mul_sum]; apply Finset.sum_congr rfl;intro i hi;ring
      _≤_:= (mul_le_mul_of_nonneg_left (h.2 j) (by norm_num)).trans_eq (by ring)

theorem halfOverlap_energy_error (n:ℕ) [NeZero n] (k:ℕ)
    (U:Site n → Step → ColorMat) (δ:ℝ) (hδ:0≤δ)
    (hU:∀ x a,‖(colorLift (U x a):COp)‖≤1)
    (hstar:∀ x a,star (colorLift (U x a):COp)=colorLift (U (torusShift n x (stepVector a)) (opposite a)))
    (hconcat:∀ (x:Site n) (r s:HIndex),
      ‖physicalOrderTransport n U x r*physicalOrderTransport n U (torusShift n x r) s-
        physicalOrderTransport n U x (r+s)‖≤(2*δ)*(indexLength r+indexLength s)^2)
    (hq:96*δ*nativeMoment 2*nativeMoment 0<1) (v:FullIndex n→ℂ):
    let T:=spectralSign (actualSignMatrix n k U) (actualSignMatrix_hermitian n k U hU hstar)
    let q:=96*δ*nativeMoment 2*nativeMoment 0
    ∑ i,‖(halfOverlapMatrix n T-bandMatrix n k U).mulVec v i‖^2≤
      (6*nativeMoment 0*(q/(1-q)))^2*∑ i,‖v i‖^2:=by
  let T:=spectralSign (actualSignMatrix n k U) (actualSignMatrix_hermitian n k U hU hstar)
  let q:=96*δ*nativeMoment 2*nativeMoment 0
  let E:=halfOverlapMatrix n T-bandMatrix n k U
  let C:=6*nativeMoment 0*(q/(1-q))
  have hq0:0≤q:=by
    dsimp [q]
    have h2:=nativeMoment_nonneg 2
    have h0:=nativeMoment_nonneg 0
    positivity
  have hq':0<1-q:=sub_pos.mpr hq
  have hC:0≤C:=by
    dsimp [C]
    have h0:=nativeMoment_nonneg 0
    positivity
  have h:=halfOverlap_weighted_error n k U δ hδ hU hstar hconcat hq
  exact weighted_matrix_schur_energy E (fullWeight n)
    (fun i j=>torusWeight_ge n nativeRate nativeRate_nonneg i.1 j.1) v C hC h.1 h.2

end
end XuGap.ActualNativeHalfOverlapEnergy
#print axioms XuGap.ActualNativeHalfOverlapEnergy.halfOverlap_weighted_error
#print axioms XuGap.ActualNativeHalfOverlapEnergy.halfOverlap_energy_error
