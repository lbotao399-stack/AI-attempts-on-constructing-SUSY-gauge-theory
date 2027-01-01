import ActualOldNativeAxialFrameTailBound432
import ActualOldNativeAxialSlidePathCore432
/-! Actual original local axial frame edge price for every
root r in the true rectangle and every ordered axis path.
Use the same extra positive edge, actual tail Stokes and
one fixed root frame; no numerical fit or weak fields.
Source-only. -/
noncomputable section
set_option maxHeartbeats 600000
set_option quotPrecheck false
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativePathEdit948
open scoped BigOperators
variable {n:ℕ}[NeZero n]

theorem actualOldAxialFrameEdgeSlideChord432
    (U:Config n)(root:Site n)(p:ℕ)(o:FrameOrder)(r:ActualStationaryRectPoint432 p)
    (e:ActualOldRectInternalEdgeIndex432 p):
    chord (actualOldAxialFrame432 U root p o r e.val.1*
      U (actualOldFramePatchSite432 root p e.val.1,e.val.2)*
      (actualOldAxialFrame432 U root p o r (actualOldRectInternalEdgeEnd432 p e))⁻¹)≤
      actualOldAxialSlideUpper432 U root p o r e.val.1 e.val.2:=by
  let i:=e.val.2
  let t:=o.symm i
  let x:=e.val.1
  let x':=actualOldRectInternalEdgeEnd432 p e
  let y:=actualOldFramePatchSite432 root p r
  let P:=actualOldRectPrefixRoute432 p o r x t
  let A:=axisRoute i (actualRectAxisDifference432 p r x i)
  let S:=actualOldRectAfterRoute432 p o r x t
  have hi:o t=i:=o.apply_symm_apply i
  have hdiff:actualRectAxisDifference432 p r x'=actualRectAxisDifference432 p r x+
      actualOldRawPatchUnit432 i:=actualOldRectNextAxisDiff432 p r e
  have hroute:actualOldFramePatchPath432 p o r x=P++A++S:=by
    unfold actualOldFramePatchPath432
    have he:actualOldFramePatchOffset432 p x-actualOldFramePatchOffset432 p r=
      actualRectAxisDifference432 p r x:=by funext j; simp only [Pi.sub_apply,actualOldFramePatchOffset432,actualRectAxisDifference432]; ring
    rw [he,actualOldRectSplitOrderedRoute432 p o r x t,hi]
  have hroute':actualOldFramePatchPath432 p o r x'=
      P++axisRoute i (actualRectAxisDifference432 p r x i+1)++S:=by
    unfold actualOldFramePatchPath432
    have he:actualOldFramePatchOffset432 p x'-actualOldFramePatchOffset432 p r=
      actualRectAxisDifference432 p r x':=by funext j; simp only [Pi.sub_apply,actualOldFramePatchOffset432,actualRectAxisDifference432]; ring
    rw [he,actualOldRectSplitOrderedRoute432 p o r x' t,hi]
    have hOff:∀j:Fin 4,j≠t→actualRectAxisDifference432 p r x' (o j)=actualRectAxisDifference432 p r x (o j):=by
      intro j hj
      have hn:o j≠i:=by intro h;apply hj;apply o.injective;exact h.trans hi.symm
      have hh:=congrFun hdiff (o j)
      change _=_+actualOldRawPatchUnit432 i (o j) at hh
      simpa only [actualOldRawPatchUnit432,if_neg hn,add_zero] using hh
    obtain ⟨hpre,hafter⟩:=actualOldAxialOffAxisRoute432 p o r x x' t hOff
    rw [hpre,hafter]
    change P++axisRoute i (actualRectAxisDifference432 p r x' i)++S=_
    have hh:=congrFun hdiff i
    change _=_+actualOldRawPatchUnit432 i i at hh
    rw [hh]
    simp [actualOldRawPatchUnit432]
  have htip:endSigned y (P++A++S)=actualOldFramePatchSite432 root p x:=by
    rw [←hroute]
    exact actualOrderedRelativeEndpoint root o (actualOldFramePatchOffset432 p r) (actualOldFramePatchOffset432 p x)
  change chord (actualOldAxialFrame432 U root p o r x*U (actualOldFramePatchSite432 root p x,i)*(actualOldAxialFrame432 U root p o r x')⁻¹)≤_
  unfold actualOldAxialFrame432
  rw [hroute,hroute',←htip]
  have h:=actualOldNativeAxialSlidePathCore432 U y P S i (actualRectAxisDifference432 p r x i)
  exact h.trans (by simpa [P,A,S,t,i,hi] using actualOldAxialTailSquareBound432 U root p o r x t)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldAxialFrameEdgeSlideChord432
