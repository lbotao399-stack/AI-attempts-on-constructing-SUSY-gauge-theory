import ActualOldCoarseBoxStraightGeometry432
import OriginalActualRepairedGaugeFrame851

/-! Actual common axial gauge on one true lifted rectangle.
Extension outside its physical injective sites is irrelevant
to every internal link/face read. Choose one true axial root
using exact actual (10.1) average, then get actual physical
internal link chord sum in that single gauge. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualRepairedGaugeFrame851
open scoped BigOperators
variable {n:ℕ}[NeZero n]

def actualOldRectInternalLinkRead432(root:Site n)(p:ℕ)
    (e:ActualOldRectInternalEdgeIndex432 p):Link n:=
  (actualOldFramePatchSite432 root p e.val.1,e.val.2)

def actualOldRectInternalLinkSet432(root:Site n)(p:ℕ):Finset (Link n):=
  Finset.univ.image (actualOldRectInternalLinkRead432 root p)

theorem actualOldRectInternalLinkReadInjective432(root:Site n)(p:ℕ)(hpn:p≤n):
    Function.Injective (actualOldRectInternalLinkRead432 root p):=by
  intro e e' h
  apply Subtype.ext
  exact Prod.ext (actualOldFramePatchSiteInjective432 root p hpn (congrArg Prod.fst h))
    (congrArg Prod.snd h)

theorem actualOldRectInternalLinkSetSum432(U:Config n)(root:Site n)(p:ℕ)(hpn:p≤n):
    (∑e∈actualOldRectInternalLinkSet432 root p,chord (U e))=
      ∑e:ActualOldRectInternalEdgeIndex432 p,chord (U (actualOldRectInternalLinkRead432 root p e)):=by
  classical
  unfold actualOldRectInternalLinkSet432
  rw [Finset.sum_image]
  exact fun _ _ _ _ h=>actualOldRectInternalLinkReadInjective432 root p hpn h

def actualOldRectAxialGaugeExtend432(U:Config n)(root:Site n)(p:ℕ)(o:FrameOrder)
    (r:ActualStationaryRectPoint432 p)(x:Site n):SU2:=by
  classical
  exact if h:∃a:ActualStationaryRectPoint432 p,actualOldFramePatchSite432 root p a=x then
    actualOldAxialFrame432 U root p o r (Classical.choose h) else 1

theorem actualOldRectAxialGaugeExtendRead432(U:Config n)(root:Site n)(p:ℕ)(hpn:p≤n)
    (o:FrameOrder)(r a:ActualStationaryRectPoint432 p):
    actualOldRectAxialGaugeExtend432 U root p o r (actualOldFramePatchSite432 root p a)=
      actualOldAxialFrame432 U root p o r a:=by
  classical
  let h:∃x:ActualStationaryRectPoint432 p,actualOldFramePatchSite432 root p x=
      actualOldFramePatchSite432 root p a:=⟨a,rfl⟩
  unfold actualOldRectAxialGaugeExtend432
  rw [dif_pos h]
  rw [actualOldFramePatchSiteInjective432 root p hpn (Classical.choose_spec h)]

theorem actualOldRectCommonAxialGaugeBound432(U:Config n)(root:Site n)(p:ℕ)(hp:0<p)(hpn:p≤n)
    (o:FrameOrder):
    ∃g:Site n→SU2,∑e∈actualOldRectInternalLinkSet432 root p,chord (gaugeFrame g U e)≤
      2*(p:ℝ)*actualOldRectOrderedFaceSum432 U root p:=by
  obtain ⟨r,hr⟩:=actualOldAxialGoodRoot432 U root p hp o
  let g:=actualOldRectAxialGaugeExtend432 U root p o r
  refine ⟨g,?_⟩
  rw [actualOldRectInternalLinkSetSum432 (gaugeFrame g U) root p hpn]
  refine (le_of_eq ?_).trans hr
  apply Finset.sum_congr rfl
  intro e _
  unfold actualOldRectInternalLinkRead432 gaugeFrame
  rw [←actualOldRectInternalEdgePhysicalEnd432 root e]
  simp only [g,actualOldRectAxialGaugeExtendRead432 U root p hpn]

end Step17Source.Occupied.Marked
