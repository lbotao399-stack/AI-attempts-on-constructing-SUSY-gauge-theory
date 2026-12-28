import XuGap.ActualNativePhysicalSignStar
namespace XuGap.ActualNativePhysicalSignSize
noncomputable section
open scoped BigOperators
open XuGap.ActualNativePhysicalSignDefect XuGap.ActualNativePhysicalSignPath XuGap.ActualNativePhysicalSignStar
open XuGap.ActualNativeQColor XuGap.ActualNativeSpinColorLift XuGap.ActualNativeTorusWeight
open XuGap.ActualNativeHaarWeights XuGap.ActualNativeBandSignHaar XuGap.ActualMagneticTransportedConvolution XuGap.ActualMagneticGroupedDefect
open XuGap.ActualMagneticSignedPaths

theorem torusNatDist_symm (n:ℕ) [NeZero n] (x y:ActualNativeTorusWeight.Site n):
    torusNatDist n x y=torusNatDist n y x:=by
  have h (u v:ActualNativeTorusWeight.Site n):torusNatDist n v u≤torusNatDist n u v:=by
    obtain ⟨r,hr,hl⟩:=torusNatDist_spec n u v
    have hx:torusShift n v (-r)=u:=by
      rw [←hr,torusShift_add,add_neg_cancel,torusShift_zero]
    have hh:=torusNatDist_le n v u (-r) hx
    rw [←hl]
    simpa [indexNatLength,Pi.neg_apply] using hh
  exact le_antisymm (h y x) (h x y)

theorem torusWeight_symm (n:ℕ) [NeZero n] (a:ℝ) (x y:ActualNativeTorusWeight.Site n):
    torusWeight n a x y=torusWeight n a y x:=by
  unfold torusWeight
  rw [torusNatDist_symm]

theorem torusWeight_diagonal (n:ℕ) [NeZero n] (a:ℝ) (x:ActualNativeTorusWeight.Site n):
    torusWeight n a x x=1:=by
  have h:=torusNatDist_le n x x 0 (torusShift_zero n x)
  have hz:torusNatDist n x x=0:=Nat.eq_zero_of_le_zero (by simpa [indexNatLength] using h)
  simp [torusWeight,hz]

theorem physicalSignKernel_row (n:ℕ) [NeZero n] (k:ℕ)
    (U:ActualNativeTorusWeight.Site n → Step → ColorMat)
    (hU:∀ x a,‖(colorLift (U x a):COp)‖≤1)
    (x:ActualNativeTorusWeight.Site n):
    ∑ y:ActualNativeTorusWeight.Site n,torusWeight n nativeRate x y*‖physicalSignKernel n k U x y‖≤nativeMoment 0:=by
  let f (r:HIndex):COp:=QColor k r*physicalOrderTransport n U x r
  let w (y:ActualNativeTorusWeight.Site n):ℝ:=torusWeight n nativeRate x y
  have hb (r:HIndex):w (torusShift n x r)*‖f r‖≤Real.exp (nativeRate*indexLength r)*‖QColor k r‖:=by
    have hn:‖f r‖≤‖QColor k r‖:=
      (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (physicalOrderTransport_norm n U hU x r))
    have hw:torusWeight n nativeRate x (torusShift n x r)≤Real.exp (nativeRate*indexLength r):=by
      simpa [indexLength] using torusWeight_path n nativeRate nativeRate_nonneg x r 0
    exact mul_le_mul hw hn (norm_nonneg _) (by positivity)
  have hs:Summable (fun r:HIndex=>w (torusShift n x r)*‖f r‖):=
    Summable.of_nonneg_of_le (fun r=>mul_nonneg (zero_le_one.trans (torusWeight_ge n nativeRate nativeRate_nonneg x _)) (norm_nonneg _)) hb (QColor_m0_summable k)
  exact (infinite_endpoint_group_bound w (torusWeight_ge n nativeRate nativeRate_nonneg x)
    (torusShift n x) f hs).trans ((hs.tsum_le_tsum hb (QColor_m0_summable k)).trans (QColor_m0_bound k))

theorem physicalSignKernel_col (n:ℕ) [NeZero n] (k:ℕ)
    (U:ActualNativeTorusWeight.Site n → Step → ColorMat)
    (hU:∀ x a,‖(colorLift (U x a):COp)‖≤1)
    (hstar:∀ x a,star (colorLift (U x a):COp)=colorLift (U (torusShift n x (stepVector a)) (opposite a)))
    (y:ActualNativeTorusWeight.Site n):
    ∑ x:ActualNativeTorusWeight.Site n,torusWeight n nativeRate x y*‖physicalSignKernel n k U x y‖≤nativeMoment 0:=by
  have h (x:ActualNativeTorusWeight.Site n):‖physicalSignKernel n k U x y‖=‖physicalSignKernel n k U y x‖:=by
    rw [←physicalSignKernel_star n k U hU hstar x y,opStar_norm]
  calc
    _=∑ x:ActualNativeTorusWeight.Site n,torusWeight n nativeRate y x*‖physicalSignKernel n k U y x‖:=by
      apply Finset.sum_congr rfl
      intro x hx
      rw [h x,torusWeight_symm n nativeRate x y]
    _≤_:=physicalSignKernel_row n k U hU y

end
end XuGap.ActualNativePhysicalSignSize
#print axioms XuGap.ActualNativePhysicalSignSize.torusNatDist_symm
#print axioms XuGap.ActualNativePhysicalSignSize.torusWeight_symm
#print axioms XuGap.ActualNativePhysicalSignSize.torusWeight_diagonal
#print axioms XuGap.ActualNativePhysicalSignSize.physicalSignKernel_row
#print axioms XuGap.ActualNativePhysicalSignSize.physicalSignKernel_col

