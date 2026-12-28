import XuGap.ActualNativePhysicalSignJ
import XuGap.ActualNativeSpectralReality
import XuGap.ActualNativeSpectralProjection
namespace XuGap.ActualNativePositiveBand
noncomputable section
open scoped BigOperators Matrix
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativePhysicalSignJ
open XuGap.ActualNativePhysicalSignSize XuGap.ActualNativePhysicalSignWeightedDefect
open XuGap.ActualNativePhysicalSignDefect XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativeSpectralReality XuGap.ActualNativeSpectralProjection
open XuGap.ActualNativeQColor XuGap.ActualNativeSpinColorLift XuGap.ActualNativeTorusWeight
open XuGap.ActualNativeBandSignHaar XuGap.ActualNativeHaarWeights XuGap.ActualMagneticSignedPaths

theorem actualSignMatrix_defect_row (n:ℕ) [NeZero n] (k:ℕ)
    (U:Site n → Step → ColorMat) (δ:ℝ) (hδ:0≤δ)
    (hU:∀ x a,‖(colorLift (U x a):COp)‖≤1)
    (hconcat:∀ (x:Site n) (r s:HIndex),
      ‖physicalOrderTransport n U x r*physicalOrderTransport n U (torusShift n x r) s-
        physicalOrderTransport n U x (r+s)‖≤(2*δ)*(indexLength r+indexLength s)^2)
    (i:FullIndex n):
    ∑ j,‖(actualSignMatrix n k U*actualSignMatrix n k U-1) i j‖≤96*δ*nativeMoment 2*nativeMoment 0:=by
  let B:=physicalSignKernel n k U
  let S:=actualSignMatrix n k U
  let E (x y:Site n):COp:=(∑ z:Site n,B x z*B z y)-(if x=y then 1 else 0)
  have hE:flatten E=S*S-1:=by
    unfold E S actualSignMatrix
    rw [flatten_sub,flatten_mul,flatten_one]
  have hd:=physicalSignKernel_defect_fromConcat n k U δ hδ hU hconcat
  have hr:=flatten_row E _ hd.1 i
  rw [hE] at hr
  have he:12*(8*δ*nativeMoment 2*nativeMoment 0)=96*δ*nativeMoment 2*nativeMoment 0:=by ring
  rw [he] at hr
  calc
    _ ≤ ∑ j,fullWeight n i j*‖(S*S-1) i j‖:=Finset.sum_le_sum (fun j _=>by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (torusWeight_ge n nativeRate nativeRate_nonneg i.1 j.1) (norm_nonneg ((S*S-1) i j)))
    _≤_:=hr

theorem actualPositiveBand (n:ℕ) [NeZero n] (k:ℕ)
    (U:Site n → Step → ColorMat) (δ:ℝ) (hδ:0≤δ)
    (hU:∀ x a,‖(colorLift (U x a):COp)‖≤1)
    (hreal:∀ x a i j,star (U x a i j)=U x a i j)
    (hstar:∀ x a,star (colorLift (U x a):COp)=colorLift (U (torusShift n x (stepVector a)) (opposite a)))
    (hconcat:∀ (x:Site n) (r s:HIndex),
      ‖physicalOrderTransport n U x r*physicalOrderTransport n U (torusShift n x r) s-
        physicalOrderTransport n U x (r+s)‖≤(2*δ)*(indexLength r+indexLength s)^2)
    (hq:96*δ*nativeMoment 2*nativeMoment 0<1):
    let S:=actualSignMatrix n k U
    let hS:=actualSignMatrix_hermitian n k U hU hstar
    let T:=spectralSign S hS
    let H:=positiveProjection S hS
    star H=H ∧ H*H=H ∧ T*jMatrix n=jMatrix n*T.map star:=by
  let S:=actualSignMatrix n k U
  let hS:=actualSignMatrix_hermitian n k U hU hstar
  let q:=96*δ*nativeMoment 2*nativeMoment 0
  have hq0:0≤q:=by
    dsimp [q]
    have h2:=nativeMoment_nonneg 2
    have h0:=nativeMoment_nonneg 0
    positivity
  have hr:=actualSignMatrix_defect_row n k U δ hδ hU hconcat
  exact ⟨positiveProjection_star S hS,positiveProjection_idem S hS q hq hr,
    spectral_sign_reality S (jMatrix n) hS (actualSignMatrix_J n k U hreal hU) q hq0 hq hr⟩

end
end XuGap.ActualNativePositiveBand
#print axioms XuGap.ActualNativePositiveBand.actualSignMatrix_defect_row
#print axioms XuGap.ActualNativePositiveBand.actualPositiveBand
