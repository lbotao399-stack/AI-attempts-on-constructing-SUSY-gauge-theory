import XuGap.NativeActualWordBackCancellation947
import XuGap.NativeActualWordTransportNorm947
import XuGap.NativePhysicalColorTensorReality947
namespace XuGap.NativeActualWordBackStar947
noncomputable section
open scoped InnerProductSpace
open XuGap.NativePTransitions947 XuGap.NativePSU2947
open XuGap.NativeDonorColorBridge947 XuGap.NativeDonorColorReality947 XuGap.NativeDonorColorCocycle947
open XuGap.NativeDonorColorEntries947 XuGap.NativePhysicalColorTensor947 XuGap.NativePhysicalColorTensorReality947
open XuGap.NativeActualWordBackCancellation947 XuGap.NativeActualWordTransportReflection947
open XuGap.NativeActualBackLinkSU947 XuGap.NativeActualReflectedBackLink947 XuGap.NativeReflectedPeriodizedEdge947
open XuGap.ActualNativeColorNorm XuGap.ActualNativeSpinColorLift
open XuGap.ActualNativeTorusWeight XuGap.ActualMagneticSignedPaths
open XuGap.NativeReflectedGrid947

theorem donorAd_star (u:U) (hu:SU u):star (donorAd u)=donorAd u⁻¹:=by
  let A:=donorAd u
  let B:=donorAd u⁻¹
  have hAB:A*B=1:=by unfold A B;rw [←donorAd_mul,mul_inv_cancel,donorAd_one]
  let I:Color→ₗᵢ[ℂ]Color:=⟨A.toLinearMap,donorAd_isometry u hu⟩
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_right ℂ
  intro w
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
  change ⟪v,A w⟫_ℂ=⟪B v,w⟫_ℂ
  have h: A (B v)=v:=by change (A*B) v=v;rw [hAB];rfl
  calc
    _=⟪A (B v),A w⟫_ℂ:=congrArg (fun z:Color=>⟪z,A w⟫_ℂ) h.symm
    _=_:=I.inner_map_map _ _

theorem actual_wordEdge_cancel (n:ℕ) [NeZero n] (eps:ℝ) (base:Vec→U) (x:Grid n) (a:Step):
    (colorLift (actualWordEdge n eps base x a):PhysSC→L[ℂ]PhysSC)*
      colorLift (actualWordEdge n eps base (torusShift n x (stepVector a)) (opposite a))=1:=by
  unfold actualWordEdge
  rw [←colorAction_matrix,←colorAction_matrix,donorEntries_action,donorEntries_action,
    ←colorAction_mul,actual_word_back_cancel,colorAction_one]

theorem actual_wordEdge_star (n:ℕ) [NeZero n] (eps:ℝ) (base:Vec→U)
    (hb:∀ x,SU (base x)) (x:Grid n) (a:Step):
    star (colorLift (actualWordEdge n eps base x a):PhysSC→L[ℂ]PhysSC)=
      colorLift (actualWordEdge n eps base (torusShift n x (stepVector a)) (opposite a)):=by
  let u:=periodizedBackLink n (backLift n eps base) x a
  let v:=periodizedBackLink n (backLift n eps base) (torusShift n x (stepVector a)) (opposite a)
  have hu:SU u:=actual_periodized_back_SU n eps base hb x a
  have h:donorAd u*donorAd v=1:=actual_word_back_cancel n eps base x a
  have h':donorAd u⁻¹*donorAd u=1:=by rw [←donorAd_mul,inv_mul_cancel,donorAd_one]
  have hh:donorAd u⁻¹=donorAd v:=by
    calc
      _=donorAd u⁻¹*(donorAd u*donorAd v):=by rw [h,mul_one]
      _=_:=by rw [←mul_assoc,h',one_mul]
  change star (colorLift (donorEntries u):PhysSC→L[ℂ]PhysSC)=colorLift (donorEntries v)
  rw [←colorAction_matrix,←colorAction_matrix,donorEntries_action,donorEntries_action,colorAction_star,donorAd_star u hu,hh]

end
end XuGap.NativeActualWordBackStar947
#print axioms XuGap.NativeActualWordBackStar947.donorAd_star
#print axioms XuGap.NativeActualWordBackStar947.actual_wordEdge_cancel
#print axioms XuGap.NativeActualWordBackStar947.actual_wordEdge_star
