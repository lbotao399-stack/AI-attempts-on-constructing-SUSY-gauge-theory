import XuGap.ActualPhysicalPointSample
import XuGap.ActualBoostDualTime
import XuGap.ActualTimeBandUndo
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace XuGap
variable {H L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H}
 (F:PointForm S.resolution.pieces)
 (hTranslate:∀ x y u v,F.read (x+y) (S.translate y u) (S.translate y v)=F.read x u v)
include hTranslate in
theorem actualCenterPoint_transport (E:ℝ) (x:Momentum):
    physicalPoint F E x=S.transport x (physicalPoint F E 0):=by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [S.transport_apply,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply]
  have hh:=S.move_inner (-x) u (physicalPoint F E 0 (S.move (-x) v))
  rw [neg_neg] at hh
  rw [←hh,physicalPoint_element,physicalPoint_element]
  have h (w:H):(S.input E).includeBand (S.move (-x) w)=S.translate (-x) ((S.input E).includeBand w):=by
    apply Subtype.ext
    change S.cut E (S.move (-x) w)=S.move (-x) (S.cut E w)
    exact DFunLike.congr_fun (S.U_cut (splitPosition (-x)) E).eq.symm w
  rw [h,h]
  simpa only [add_neg_cancel] using (hTranslate x (-x) ((S.input E).includeBand u) ((S.input E).includeBand v)).symm
include hTranslate in
theorem actualCenterPoint_moving (E:ℝ) (x:Momentum):
    S.moving (physicalPoint F E 0) E 1 x=physicalPoint F E x:=by
  unfold JointSpectrum.moving
  rw [one_smul,show compressed (S.cut E) (physicalPoint F E 0)=physicalPoint F E 0 from physicalPoint_nested F le_rfl 0,
    ←actualCenterPoint_transport F hTranslate E x]
include hTranslate in
theorem actualCenterPoint_cont {E:ℝ} (hE:0≤E):Continuous (physicalPoint F E):=by
  have h : S.moving (physicalPoint F E 0) E 1=physicalPoint F E:=funext (actualCenterPoint_moving F hTranslate E)
  rw [←h]
  exact (S.moving_regular _ hE 1).cont
variable (A:LorentzAction S L) (a:L) (τ:ℝ) (ha:A.momentum a=rapidityMap actualLongitudinalAxis τ)
include hTranslate ha in
theorem actualCenterPoint_time_transport (E:ℝ) (t:ℝ) (x:Momentum):
    actualTimeBand S E (actualBoostTimeAxis τ) t (physicalPoint F E x)=
      physicalPoint F E ((A.position a).symm (t • axis 0)+x):=by
  rw [actualTimeBand_matches S E _ _ _ (physicalPoint_nested F le_rfl x)]
  rw [S.transport_apply,actualBoostDualTime_move A τ t a ha,
    ←neg_smul,actualBoostDualTime_move A τ (-t) a ha,neg_smul,map_neg,←S.transport_apply]
  rw [actualCenterPoint_transport F hTranslate E x,←S.transport_add,←actualCenterPoint_transport F hTranslate E _]
#print axioms XuGap.actualCenterPoint_transport
#print axioms XuGap.actualCenterPoint_moving
#print axioms XuGap.actualCenterPoint_cont
#print axioms XuGap.actualCenterPoint_time_transport
end XuGap
