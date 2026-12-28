import XuGap.ActualDilatedPointCovariance
import XuGap.ActualSeminormRegular
import XuGap.ActualRefinedPairVacuum
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 (S:JointSpectrum H) (r:ℝ) (hr:0<r)
def actualDilatedCoreMap (U:Module.End ℂ S.resolution.smooth):
    Module.End ℂ (actualDilatedSpectrum S r hr).resolution.smooth:=
  (actualDilatedCoreEquiv S r hr).toLinearMap.comp (U.comp (actualDilatedCoreEquiv S r hr).symm.toLinearMap)
theorem actualDilatedCoreMap_value (U:Module.End ℂ S.resolution.smooth) (v:(actualDilatedSpectrum S r hr).resolution.smooth):
    (actualDilatedCoreMap S r hr U v:H)=(U ((actualDilatedCoreEquiv S r hr).symm v):H):=rfl
theorem actualDilatedCoreMap_mul (U V:Module.End ℂ S.resolution.smooth):
    actualDilatedCoreMap S r hr (U*V)=actualDilatedCoreMap S r hr U*actualDilatedCoreMap S r hr V:=by
  ext v
  simp [actualDilatedCoreMap]
theorem actualDilatedCoreMap_add (U V:Module.End ℂ S.resolution.smooth):
    actualDilatedCoreMap S r hr (U+V)=actualDilatedCoreMap S r hr U+actualDilatedCoreMap S r hr V:=by
  ext v
  simp [actualDilatedCoreMap]
theorem actualDilatedCoreMap_zero:actualDilatedCoreMap S r hr 0=0:=by ext v;simp [actualDilatedCoreMap]
theorem actualDilatedCoreMap_shift (U:Module.End ℂ S.resolution.smooth) (x:Momentum):
    actualDilatedCoreMap S r hr (S.shiftCore (r • x) U)=
      (actualDilatedSpectrum S r hr).shiftCore x (actualDilatedCoreMap S r hr U):=by
  let E:=actualDilatedCoreEquiv S r hr
  have h (y:Momentum) (w:(actualDilatedSpectrum S r hr).resolution.smooth):
      E.symm ((actualDilatedSpectrum S r hr).translate y w)=S.translate (r • y) (E.symm w):=by
    apply Subtype.ext
    change (actualDilatedSpectrum S r hr).move y w=S.move (r • y) w
    rw [actualDilatedSpectrum_move]
  ext v
  change S.move (r • x) (U (S.translate (-(r • x)) (E.symm v)):H)=
    (actualDilatedSpectrum S r hr).move x (U (E.symm ((actualDilatedSpectrum S r hr).translate (-x) v)):H)
  rw [actualDilatedSpectrum_move,h,smul_neg]
theorem actualDilatedCoreMap_formal (U V:Module.End ℂ S.resolution.smooth)
    (hAdj:∀ u v:S.resolution.smooth,⟪(U u:H),(v:H)⟫_ℂ=⟪(u:H),(V v:H)⟫_ℂ)
    (u v:(actualDilatedSpectrum S r hr).resolution.smooth):
    ⟪(actualDilatedCoreMap S r hr U u:H),(v:H)⟫_ℂ=
      ⟪(u:H),(actualDilatedCoreMap S r hr V v:H)⟫_ℂ:=hAdj ((actualDilatedCoreEquiv S r hr).symm u) ((actualDilatedCoreEquiv S r hr).symm v)
theorem actualDilatedCoreMap_regular (U:Module.End ℂ S.resolution.smooth)
    (hU:ActualSeminormRegular S U):
    ActualSeminormRegular (actualDilatedSpectrum S r hr) (actualDilatedCoreMap S r hr U):=by
  intro m
  let E:=actualDilatedCoreEquiv S r hr
  have h (w:S.resolution.smooth):
      (actualDilatedSpectrum S r hr).resolution.pieces.p m (E w)≤
        2*(1+r)^m*S.resolution.pieces.p (2+m) w:=
    actualSmooth_scaledCut_p_le S (actualDilatedSpectrum S r hr) r hr (actualDilatedSpectrum_cut S r hr) w m
  obtain ⟨n,C,hC,hb⟩:=hU (2+m)
  refine ⟨2+n,2*(1+r)^m*C*(2*(1+r⁻¹)^n),by positivity,fun v=>?_⟩
  change (actualDilatedSpectrum S r hr).resolution.pieces.p m (E (U (E.symm v)))≤_
  refine (h _).trans ((mul_le_mul_of_nonneg_left (hb _) (by positivity)).trans ?_)
  calc
    _= (2*(1+r)^m*C)*S.resolution.pieces.p n (E.symm v):=by ring
    _≤_ := (mul_le_mul_of_nonneg_left (actualDilatedCoreEquiv_inv_p S r hr n v) (by positivity)).trans_eq (by ring)
#print axioms XuGap.actualDilatedCoreMap
#print axioms XuGap.actualDilatedCoreMap_value
#print axioms XuGap.actualDilatedCoreMap_mul
#print axioms XuGap.actualDilatedCoreMap_add
#print axioms XuGap.actualDilatedCoreMap_zero
#print axioms XuGap.actualDilatedCoreMap_shift
#print axioms XuGap.actualDilatedCoreMap_formal
#print axioms XuGap.actualDilatedCoreMap_regular
end XuGap
