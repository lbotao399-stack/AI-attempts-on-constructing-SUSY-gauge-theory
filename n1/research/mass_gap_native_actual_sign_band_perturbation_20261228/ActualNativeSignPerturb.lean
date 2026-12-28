import XuGap.ActualNativeOrderPerturb
import XuGap.ActualNativePhysicalSignMatrix
namespace XuGap.ActualNativeSignPerturb
noncomputable section
set_option maxHeartbeats 1500000
open scoped BigOperators Matrix InnerProductSpace ComplexConjugate
open XuGap.ActualNativeOrderPerturb XuGap.ActualNativePhysicalSignMatrix
open XuGap.ActualNativePhysicalSignDefect XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativePhysicalSignSize XuGap.ActualNativePhysicalSignStar
open XuGap.ActualNativeQColor XuGap.ActualNativeSpinColorLift
open XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights XuGap.ActualNativeBandSignHaar
open XuGap.ActualMagneticTransportedConvolution XuGap.ActualMagneticGroupedDefect
open XuGap.ActualMagneticSignedPaths

theorem physicalSignKernel_difference (n:ℕ) [NeZero n] (k:ℕ) (U V:ActualNativeTorusWeight.Site n → ActualMagneticSignedPaths.Step → ActualNativePhysicalSignPath.ColorMat)
    (hU:∀ x a,‖(colorLift (U x a):ActualNativeQColor.COp)‖ ≤ 1)
    (hV:∀ x a,‖(colorLift (V x a):ActualNativeQColor.COp)‖ ≤ 1)
    (x y:Site n):
    physicalSignKernel n k U x y-physicalSignKernel n k V x y=
      ∑' r:HIndex,if torusShift n x r=y then
        QColor k r*(physicalOrderTransport n U x r-physicalOrderTransport n V x r) else 0:=by
  let f (r:HIndex):COp:=if torusShift n x r=y then QColor k r*physicalOrderTransport n U x r else 0
  let g (r:HIndex):COp:=if torusShift n x r=y then QColor k r*physicalOrderTransport n V x r else 0
  have hf:Summable f:=Summable.of_norm (Summable.of_nonneg_of_le (fun _=>norm_nonneg _)
    (transportedKernel_term_norm _ _ _ (physicalOrderTransport_norm n U hU) x y) (QColor_summable k))
  have hg:Summable g:=Summable.of_norm (Summable.of_nonneg_of_le (fun _=>norm_nonneg _)
    (transportedKernel_term_norm _ _ _ (physicalOrderTransport_norm n V hV) x y) (QColor_summable k))
  change (∑' r,f r)-(∑' r,g r)=_
  rw [←hf.tsum_sub hg]
  apply tsum_congr
  intro r
  unfold f g
  split_ifs <;> simp [mul_sub]

/-- Actual weighted physical sign row difference, preserving every
integer lift and actual endpoint.  There is no site-count factor. -/
theorem physicalSignKernel_perturb_row (n:ℕ) [NeZero n] (k:ℕ) (U V:ActualNativeTorusWeight.Site n → ActualMagneticSignedPaths.Step → ActualNativePhysicalSignPath.ColorMat)
    (hU:∀ x a,‖(colorLift (U x a):ActualNativeQColor.COp)‖ ≤ 1)
    (hV:∀ x a,‖(colorLift (V x a):ActualNativeQColor.COp)‖ ≤ 1)
    (ε:ℝ) (hε:0 ≤ ε)
    (hUV:∀ x a,‖(colorLift (U x a):ActualNativeQColor.COp)-colorLift (V x a)‖ ≤ ε)
    (x:Site n):
    ∑ y:Site n,torusWeight n nativeRate x y*‖physicalSignKernel n k U x y-physicalSignKernel n k V x y‖ ≤ ε*nativeMoment 1:=by
  let f (r:HIndex):COp:=QColor k r*(physicalOrderTransport n U x r-physicalOrderTransport n V x r)
  let w (y:Site n):ℝ:=torusWeight n nativeRate x y
  let b (r:HIndex):ℝ:=Real.exp (nativeRate*indexLength r)*‖QColor k r‖*(1+indexLength r)
  have hb0:Summable b:=by
    simpa [b,nativeRate,mul_comm,mul_left_comm,mul_assoc] using QColor_weighted_summable k 1
  have hb1:(∑' r,b r) ≤ nativeMoment 1:=by
    simpa [b,nativeRate,nativeMoment,mul_comm,mul_left_comm,mul_assoc] using QColor_weighted_uniform k 1
  have hs (r:HIndex):w (torusShift n x r)*‖f r‖ ≤ ε*b r:=by
    have hlen:0 ≤ indexLength r:=Finset.sum_nonneg (fun _ _=>abs_nonneg _)
    have hf:‖f r‖ ≤ ‖QColor k r‖*(indexLength r*ε):=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (physicalOrderTransport_perturb n U V hU hV ε hε hUV x r) (norm_nonneg _))
    have hw:torusWeight n nativeRate x (torusShift n x r) ≤ Real.exp (nativeRate*indexLength r):=by
      simpa [indexLength] using torusWeight_path n nativeRate nativeRate_nonneg x r 0
    calc
      _ ≤ Real.exp (nativeRate*indexLength r)*(‖QColor k r‖*(indexLength r*ε)):=
        mul_le_mul hw hf (norm_nonneg _) (by positivity)
      _ ≤ Real.exp (nativeRate*indexLength r)*(‖QColor k r‖*((1+indexLength r)*ε)):=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hε) (norm_nonneg _)) (by positivity)
      _=ε*b r:=by unfold b;ring
  have hs':Summable (fun r:HIndex=>w (torusShift n x r)*‖f r‖):=
    Summable.of_nonneg_of_le (fun r=>mul_nonneg (zero_le_one.trans (torusWeight_ge n nativeRate nativeRate_nonneg x _)) (norm_nonneg _)) hs (hb0.mul_left ε)
  simp_rw [physicalSignKernel_difference n k U V hU hV]
  change ∑ y:Site n,w y*‖∑' r:HIndex,if torusShift n x r=y then f r else 0‖ ≤ _
  have hh:=hs'.tsum_le_tsum hs (hb0.mul_left ε)
  rw [tsum_mul_left] at hh
  exact (infinite_endpoint_group_bound w (torusWeight_ge n nativeRate nativeRate_nonneg x)
    (torusShift n x) f hs').trans (hh.trans (mul_le_mul_of_nonneg_left hb1 hε))

theorem physicalSignKernel_perturb_col (n:ℕ) [NeZero n] (k:ℕ) (U V:ActualNativeTorusWeight.Site n → ActualMagneticSignedPaths.Step → ActualNativePhysicalSignPath.ColorMat)
    (hU:∀ x a,‖(colorLift (U x a):ActualNativeQColor.COp)‖ ≤ 1)
    (hV:∀ x a,‖(colorLift (V x a):ActualNativeQColor.COp)‖ ≤ 1)
    (hstarU:∀ x a,star (colorLift (U x a):ActualNativeQColor.COp)=colorLift (U (torusShift n x (stepVector a)) (opposite a)))
    (hstarV:∀ x a,star (colorLift (V x a):ActualNativeQColor.COp)=colorLift (V (torusShift n x (stepVector a)) (opposite a)))
    (ε:ℝ) (hε:0 ≤ ε)
    (hUV:∀ x a,‖(colorLift (U x a):ActualNativeQColor.COp)-colorLift (V x a)‖ ≤ ε)
    (y:Site n):
    ∑ x:Site n,torusWeight n nativeRate x y*‖physicalSignKernel n k U x y-physicalSignKernel n k V x y‖ ≤ ε*nativeMoment 1:=by
  have h (x:Site n):‖physicalSignKernel n k U x y-physicalSignKernel n k V x y‖=
      ‖physicalSignKernel n k U y x-physicalSignKernel n k V y x‖:=by
    calc
      _=‖star (physicalSignKernel n k U x y-physicalSignKernel n k V x y)‖:=(opStar_norm _).symm
      _=_:=by
        let A:=physicalSignKernel n k U x y
        let B:=physicalSignKernel n k V x y
        have hs:star (A-B)=star A-star B:=by
          let adj:ActualNativeQColor.COp ≃ₗᵢ⋆[ℂ] ActualNativeQColor.COp:=ContinuousLinearMap.adjoint
          change adj (A-B)=adj A-adj B
          exact map_sub adj A B
        change ‖star (A-B)‖= _
        rw [hs]
        unfold A B
        rw [physicalSignKernel_star n k U hU hstarU x y,physicalSignKernel_star n k V hV hstarV x y]
  calc
    _=∑ x:Site n,torusWeight n nativeRate y x*‖physicalSignKernel n k U y x-physicalSignKernel n k V y x‖:=by
      apply Finset.sum_congr rfl
      intro x hx
      rw [h x,torusWeight_symm n nativeRate x y]
    _ ≤ _:=physicalSignKernel_perturb_row n k U V hU hV ε hε hUV y

theorem actualSignMatrix_perturb (n:ℕ) [NeZero n] (k:ℕ) (U V:ActualNativeTorusWeight.Site n → ActualMagneticSignedPaths.Step → ActualNativePhysicalSignPath.ColorMat)
    (hU:∀ x a,‖(colorLift (U x a):ActualNativeQColor.COp)‖ ≤ 1)
    (hV:∀ x a,‖(colorLift (V x a):ActualNativeQColor.COp)‖ ≤ 1)
    (hstarU:∀ x a,star (colorLift (U x a):ActualNativeQColor.COp)=colorLift (U (torusShift n x (stepVector a)) (opposite a)))
    (hstarV:∀ x a,star (colorLift (V x a):ActualNativeQColor.COp)=colorLift (V (torusShift n x (stepVector a)) (opposite a)))
    (ε:ℝ) (hε:0 ≤ ε)
    (hUV:∀ x a,‖(colorLift (U x a):ActualNativeQColor.COp)-colorLift (V x a)‖ ≤ ε):
    let D:=actualSignMatrix n k U-actualSignMatrix n k V
    (∀ i,∑ j,fullWeight n i j*‖D i j‖ ≤ 12*(ε*nativeMoment 1))∧
    (∀ j,∑ i,fullWeight n i j*‖D i j‖ ≤ 12*(ε*nativeMoment 1)):=by
  let B (x y:Site n):COp:=physicalSignKernel n k U x y-physicalSignKernel n k V x y
  have he:flatten B=actualSignMatrix n k U-actualSignMatrix n k V:=
    flatten_sub (physicalSignKernel n k U) (physicalSignKernel n k V)
  have hr:=flatten_row B _ (physicalSignKernel_perturb_row n k U V hU hV ε hε hUV)
  have hc:=flatten_col B _ (physicalSignKernel_perturb_col n k U V hU hV hstarU hstarV ε hε hUV)
  rw [he] at hr hc
  exact ⟨hr,hc⟩

end
end XuGap.ActualNativeSignPerturb
#print axioms XuGap.ActualNativeSignPerturb.physicalSignKernel_difference
#print axioms XuGap.ActualNativeSignPerturb.physicalSignKernel_perturb_row
#print axioms XuGap.ActualNativeSignPerturb.physicalSignKernel_perturb_col

#print axioms XuGap.ActualNativeSignPerturb.actualSignMatrix_perturb
