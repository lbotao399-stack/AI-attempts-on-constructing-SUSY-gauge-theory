import ActualOldCommonAxialGaugeRectangle432
import ActualOldCoarseBoxFaceRoster432

/-! Actual original (10.1) slide for each fixed added edge, rather than
the averaged total. Weak internal face cap a gives one common axial
gauge with every transformed internal link ≤8 p a, no p⁴ volume.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualRepairedGaugeFrame851
noncomputable section
open scoped BigOperators
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩

theorem actualOldAxialSlidePointwiseWeak432(U:Config N.val)(root:Site N.val)(p:ℕ)(o:FrameOrder)
    (r x:ActualStationaryRectPoint432 p)(i:Fin 4)(a:ℝ)(ha:0≤a)
    (hFace:∀f:ActualOldRectInternalSortedFace432 p,
      chord (plaquetteGroup U (actualOldFramePatchSite432 root p f.val.1)
        f.val.2.1 f.val.2.2)≤a):
    actualOldAxialSlideUpper432 U root p o r x i≤8*(p:ℝ)*a:=by
  classical
  unfold actualOldAxialSlideUpper432
  have hval:∀j:Fin 4,(if o.symm i<o.symm j then
      ∑k:ActualRectAxisOccurrence432 p r x j,chord (plaquetteGroup U
        (actualOldFramePatchSite432 root p (actualOldAxialSlideFace432 p o r x i j k)) i j)
      else 0)≤(p:ℝ)*a:=by
    intro j
    split
    · rename_i ho
      have hij:i≠j:=fun h=>by simpa [h] using ho
      have hh:∀k:ActualRectAxisOccurrence432 p r x j,
          chord (plaquetteGroup U (actualOldFramePatchSite432 root p
            (actualOldAxialSlideFace432 p o r x i j k)) i j)≤a:=by
        intro k
        obtain ⟨hi,hj⟩:=actualOldAxialSlideFaceInternal432 p o i j ho
          ⟨(r,x),k⟩
        rcases lt_or_gt_of_ne hij with h|h
        · exact hFace ⟨(_,i,j),h,hi,hj⟩
        · rw [actualOldNativePlaquetteGroupSwap432,nativeChordInv]
          exact hFace ⟨(_,j,i),h,hj,hi⟩
      have hc:Fintype.card (ActualRectAxisOccurrence432 p r x j)≤p:=by
        simp [ActualRectAxisOccurrence432,actualRectAxisDifference432]
        have hr: (r j).val<p:=(r j).isLt
        have hx: (x j).val<p:=(x j).isLt
        omega
      calc
        _≤∑k:ActualRectAxisOccurrence432 p r x j,a:=Finset.sum_le_sum fun k _=>hh k
        _≤_:=by
          simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) ha
    · positivity
  have hs:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>hval j)
  simp [Finset.sum_const,nsmul_eq_mul] at hs
  linarith

theorem actualOldRectAxialPointwiseWeak432(U:Config N.val)(root:Site N.val)(p:ℕ)(hpn:p≤N.val)
    (o:FrameOrder)(r:ActualStationaryRectPoint432 p)(a:ℝ)(ha:0≤a)
    (hFace:∀f:ActualOldRectInternalSortedFace432 p,
      chord (plaquetteGroup U (actualOldFramePatchSite432 root p f.val.1)
        f.val.2.1 f.val.2.2)≤a):
    ∀e∈actualOldRectInternalLinkSet432 root p,
      chord (gaugeFrame (actualOldRectAxialGaugeExtend432 U root p o r) U e)≤8*(p:ℝ)*a:=by
  classical
  intro e he
  obtain ⟨q,_,rfl⟩:=Finset.mem_image.mp he
  unfold actualOldRectInternalLinkRead432 gaugeFrame
  rw [←actualOldRectInternalEdgePhysicalEnd432 root q]
  simp only [actualOldRectAxialGaugeExtendRead432 U root p hpn]
  exact (actualOldAxialFrameEdgeSlideChord432 U root p o r q).trans
    (actualOldAxialSlidePointwiseWeak432 U root p o r q.val.1 q.val.2 a ha hFace)

end
end Step17Source.Occupied.Marked
