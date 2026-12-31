import ActualOldAxialTailSquarePrice432

/-! Actual original local axial frame edge price for every
root r in the true rectangle and every ordered axis path.
Use the same extra positive edge, actual tail Stokes and
one fixed root frame; no numerical fit or weak fields.
Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativePathEdit948
open scoped BigOperators
variable {n:ℕ}[NeZero n]

def actualOldAxialFrame432(U:Config n)(root:Site n)(p:ℕ)(o:FrameOrder)
    (r x:ActualStationaryRectPoint432 p):SU2:=
  signedTransport U (actualOldFramePatchSite432 root p r) (actualOldFramePatchPath432 p o r x)

def actualOldAxialSlideUpper432(U:Config n)(root:Site n)(p:ℕ)(o:FrameOrder)
    (r x:ActualStationaryRectPoint432 p)(i:Fin 4):ℝ:=
  2*∑j:Fin 4,if o.symm i<o.symm j then
    ∑k:ActualRectAxisOccurrence432 p r x j,chord (plaquetteGroup U
      (actualOldFramePatchSite432 root p (actualOldAxialSlideFace432 p o r x i j k)) i j)
    else 0

/-- True tail after the i-axis prefix. Every later axis
prefix is the same actual rectangle physical point. -/
theorem actualOldAxialTailSquareBound432(U:Config n)(root:Site n)(p:ℕ)(o:FrameOrder)
    (r x:ActualStationaryRectPoint432 p)(t:Fin 4):
    signedSquarePrice U
      (endSigned (actualOldFramePatchSite432 root p r)
        (actualOldRectPrefixRoute432 p o r x t++
          axisRoute (o t) (actualRectAxisDifference432 p r x (o t))))
      (.inl (o t)) (actualOldRectAfterRoute432 p o r x t)≤
      actualOldAxialSlideUpper432 U root p o r x (o t):=by
  have h0:=actualOldRectPrefixNativeRead432 root p o r x 0
  have h1:=actualOldRectPrefixNativeRead432 root p o r x 1
  have h2:=actualOldRectPrefixNativeRead432 root p o r x 2
  have h3:=actualOldRectPrefixNativeRead432 root p o r x 3
  simp [actualOldRectPrefixRoute432,endSigned] at h0 h1 h2 h3
  unfold actualOldAxialSlideUpper432
  rw [←o.sum_comp]
  fin_cases t
  · simp only [Equiv.symm_apply_apply,Fin.sum_univ_four,actualOldRectPrefixRoute432,
      actualOldRectAfterRoute432]
    norm_num
    simp only [List.nil_append,List.append_nil,actualOldSignedSquarePriceAppend432,←endSigned_append]
    rw [h1,h2,h3]
    linarith [actualOldRectAxialLaterGroupPrice432 U root p o r x (o 0) (o 1),
      actualOldRectAxialLaterGroupPrice432 U root p o r x (o 0) (o 2),
      actualOldRectAxialLaterGroupPrice432 U root p o r x (o 0) (o 3)]
  · simp only [Equiv.symm_apply_apply,Fin.sum_univ_four,actualOldRectPrefixRoute432,
      actualOldRectAfterRoute432]
    norm_num
    simp only [List.nil_append,List.append_nil,actualOldSignedSquarePriceAppend432,←endSigned_append]
    rw [h2,h3]
    linarith [actualOldRectAxialLaterGroupPrice432 U root p o r x (o 1) (o 2),
      actualOldRectAxialLaterGroupPrice432 U root p o r x (o 1) (o 3)]
  · simp only [Equiv.symm_apply_apply,Fin.sum_univ_four,actualOldRectPrefixRoute432,
      actualOldRectAfterRoute432]
    norm_num
    simp only [List.nil_append,List.append_nil]
    rw [h3]
    exact actualOldRectAxialLaterGroupPrice432 U root p o r x (o 2) (o 3)
  · simp [actualOldRectAfterRoute432,signedSquarePrice,Fin.sum_univ_four]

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
      actualRectAxisDifference432 p r x:=by funext j;unfold actualOldFramePatchOffset432 actualRectAxisDifference432;ring
    rw [he,actualOldRectSplitOrderedRoute432 p o r x t,hi]
    rfl
  have hroute':actualOldFramePatchPath432 p o r x'=
      P++axisRoute i (actualRectAxisDifference432 p r x i+1)++S:=by
    unfold actualOldFramePatchPath432
    have he:actualOldFramePatchOffset432 p x'-actualOldFramePatchOffset432 p r=
      actualRectAxisDifference432 p r x':=by funext j;unfold actualOldFramePatchOffset432 actualRectAxisDifference432;ring
    rw [he,actualOldRectSplitOrderedRoute432 p o r x' t,hi]
    have hpre:actualOldRectPrefixRoute432 p o r x' t=P:=by
      dsimp [P,t];fin_cases t <;> simp [actualOldRectPrefixRoute432,hdiff,actualOldRawPatchUnit432,hi]
    have hafter:actualOldRectAfterRoute432 p o r x' t=S:=by
      dsimp [S,t];fin_cases t <;> simp [actualOldRectAfterRoute432,hdiff,actualOldRawPatchUnit432,hi]
    rw [hpre,hafter,hdiff]
    simp [actualOldRawPatchUnit432,i]
  have hnext:actualOldAxialFrame432 U root p o r x'=
      signedTransport U y ((P++A)++(.inl i)::S):=by
    unfold actualOldAxialFrame432
    rw [hroute',signedTransport_append,signedTransport_append,signedTransport_append,
      signedTransport_append]
    rw [←actualOldSignedAxisInsertTransport432 U (endSigned y P),
      ←actualOldSignedAxisInsertEnd432 (endSigned y P),endSigned_append]
    simp [A,signedTransport_append]
  have htip:endSigned y (P++A++S)=actualOldFramePatchSite432 root p x:=by
    rw [←hroute]
    exact actualOrderedRelativeEndpoint root o (actualOldFramePatchOffset432 p r)
      (actualOldFramePatchOffset432 p x)
  unfold actualOldAxialFrame432 at *
  rw [hroute,hnext,←htip,signedTransport_append,signedTransport_append]
  apply (XuGap.ActualNativeGroupedPathPrice851.normalizedLeFrob _ _).trans
  rw [mul_assoc,XuGap.ActualNativeNonabelianPathStokes948.chord_left]
  rw [chord_symm]
  exact (signedStokesChord U (endSigned y (P++A)) (.inl i) S).trans (by
    simpa [P,A,S,t,i,hi] using actualOldAxialTailSquareBound432 U root p o r x t)

end Step17Source.Occupied.Marked
