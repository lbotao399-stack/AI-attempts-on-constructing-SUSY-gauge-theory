import Step05ActualOriginalPeriodicPatchMeeting432
import Step05ActualOriginalRepairLiftedCellOwnership432

/-! Exact periodic one-pass matching: local retained piece near the
query iff it is an actual lift of a global periodic-retained ID.
Uses complete actual meeting parent list; no local substitute rank.
Native replay pending. -/
namespace XuGap.ActualRepairRectCuts432
open ActualNativeFaceSelectorBall851 ActualRepairInstructionOrbit851
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
local instance (W : Rect) : DecidablePred (meets W) := Classical.decPred _
variable {n:ℕ}[NeZero n]
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
local instance (R:ℕ):DecidableEq (RecordDisplacement R):=Classical.decEq _
local instance : NeZero (384*n):=⟨by have hn:=NeZero.ne n;omega⟩

theorem actualShiftedPeriodicParentMeetingAll432 {H:ℕ}
    (parents:Finset (PeriodicRect432 n H))(P:PeriodicRect432 n H)(t:Index):
    actualMeetingParents432 (shiftParentList432 (periodicParentLifts432 parents P) t)
      (shiftRect432 (standardRectLift432 P) t)=
      shiftParentList432 (periodicParentLifts432 parents P) t:=by
  classical
  ext Q
  constructor
  · intro h;exact (Finset.mem_filter.mp h).1
  · intro h
    obtain ⟨R,hR,rfl⟩:=Finset.mem_image.mp h
    obtain ⟨S,_,hS⟩:=Finset.mem_biUnion.mp hR
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨R,hR,rfl⟩,
      (shiftRectMeets432 _ _ t).mpr (Finset.mem_filter.mp hS).2⟩

theorem actualPeriodicPatchRetainedEq432 {H:ℕ}
    (r:ℕ)(a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
    (parents:Finset (PeriodicRect432 n H))(x:Site n)(d D:ℕ)
    (hD:d+4*H≤D)(hN:D+4*H<n)(hlarge:8*H<n)
    (P:PeriodicRect432 n H)(k:Index)(R:Rect)
    (hP:meets (queryWindowRect432 x d)
      (shiftRect432 (standardRectLift432 P) (periodShiftVector432 n k))):
    retainedPiece (periodicWindowParents432 parents x D) (rectOriginalRank432 r a)
      (shiftRect432 (standardRectLift432 P) (periodShiftVector432 n k))
      (shiftRect432 R (periodShiftVector432 n k))↔
    retainedPiece (periodicParentLifts432 parents P) (rectOriginalRank432 r a)
      (standardRectLift432 P) R:=by
  have hM:=actualPeriodicWindowMeetingSet432 parents x d D hD hN hlarge P k hP
  rw [←actualShiftedPeriodicParentMeetingAll432 parents P (periodShiftVector432 n k)] at hM
  exact (actualRetainedPieceLocal432 _ _ _ _ _ hM).trans
    (actualRetainedPieceShift432 _ _ _ _ _ (fun Q=>actualPeriodicRankShift432 r a Q k))

theorem meetsWindowOfSubrect432 (W R P:Rect)(hRP:subrect R P)(h:meets W R):
    meets W P:=by
  intro j
  exact ⟨(h j).1.trans (hRP j).2,(hRP j).1.trans (h j).2⟩

theorem periodicRetainedLiftsMem432 {H:ℕ}
    (r:ℕ)(a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
    (parents:Finset (PeriodicRect432 n H))(P:PeriodicRect432 n H)(R:Rect):
    R∈periodicRetainedLifts432 r a parents P↔
      retainedPiece (periodicParentLifts432 parents P) (rectOriginalRank432 r a)
        (standardRectLift432 P) R:=by
  classical
  unfold periodicRetainedLifts432
  constructor
  · intro h;exact (Finset.mem_filter.mp h).2
  · intro h;exact Finset.mem_filter.mpr ⟨h.2.1,h⟩

theorem periodicRetainedNormalizedMem432 {H:ℕ}
    (r:ℕ)(a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
    (parents:Finset (PeriodicRect432 n H))(P:PeriodicRect432 n H)(R:Rect)
    (hR:R∈periodicRetainedLifts432 r a parents P)
    (hw:∀j,R.hi j-R.lo j≤(4*H:ℤ)):
    normalizeRect432 H R hw∈periodicRetainedPieces432 r a parents P:=by
  classical
  unfold periodicRetainedPieces432
  exact Finset.mem_image.mpr ⟨⟨R,hR⟩,Finset.mem_attach _ _,rfl⟩

theorem periodicRetainedNormalizedUnpack432 {H:ℕ}
    (r:ℕ)(a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
    (parents:Finset (PeriodicRect432 n H))(P Q:PeriodicRect432 n H)
    (hQ:Q∈periodicRetainedPieces432 r a parents P):
    ∃R:Rect,∃hR:R∈periodicRetainedLifts432 r a parents P,
      ∃hw:∀j,R.hi j-R.lo j≤(4*H:ℤ),normalizeRect432 H R hw=Q:=by
  classical
  unfold periodicRetainedPieces432 at hQ
  obtain ⟨R,_,he⟩:=Finset.mem_image.mp hQ
  exact ⟨R.val,R.property,_,he⟩

/-- The EXACT retained periodic pass agrees with the local lifted
pass for every rectangle meeting the smaller window. This consumes
the actual complete meeting list equality (not partial read list). -/
theorem actualPeriodicPatchRetainPass432 {H:ℕ}
    (r:ℕ)(a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
    (parents:Finset (PeriodicRect432 n H))(x:Site n)(d D:ℕ)
    (hD:d+4*H≤D)(hN:D+4*H<n)(hlarge:8*H<n):
    (actualLiftRetainAll432 (periodicWindowParents432 parents x D)
      (rectOriginalRank432 r a)).filter (meets (queryWindowRect432 x d))=
        periodicWindowParents432 (periodicRetainAll432 r a parents) x d:=by
  classical
  let LP:=periodicWindowParents432 parents x D
  let rank:=rectOriginalRank432 r a
  have hSmall:d+4*H<n:=hD.trans_lt (by omega)
  ext R
  constructor
  · intro h
    obtain ⟨hRet,hWin⟩:=Finset.mem_filter.mp h
    obtain ⟨P1,hP1,hRP⟩:=Finset.mem_biUnion.mp hRet
    have hR:retainedPiece LP rank P1 R:=(Finset.mem_filter.mp hRP).2
    obtain ⟨P,hP,hPlift⟩:=Finset.mem_biUnion.mp hP1
    obtain ⟨k,hPk,_⟩:=periodicWindowLiftUnpack432 x D P P1 hPlift
    have hWinP:=meetsWindowOfSubrect432 _ R P1 (cutPiece_subrect LP P1 R hR.2.1) hWin
    let t:=periodShiftVector432 n k
    let R0:=shiftRect432 R (-t)
    have hR0:shiftRect432 R0 t=R:=by
      simpa [R0] using shiftRectInverse432 R (-t)
    have hRet0:retainedPiece (periodicParentLifts432 parents P) rank
        (standardRectLift432 P) R0:=
      (actualPeriodicPatchRetainedEq432 r a parents x d D hD hN hlarge P k R0
        (by rw [←hPk];exact hWinP)).mp (by rw [hR0,←hPk];exact hR)
    have hR0mem:= (periodicRetainedLiftsMem432 r a parents P R0).mpr hRet0
    have hw:∀j,R0.hi j-R0.lo j≤(4*H:ℤ):=fun j=>
      (rectWidthSub432 (cutPiece_subrect _ _ _ hRet0.2.1) j).trans
        (standardWidthBound432 P j)
    let Q : PeriodicRect432 n H := normalizeRect432 (n:=n) H R0 hw
    have hQ:Q∈periodicRetainAll432 r a parents:=
      Finset.mem_biUnion.mpr ⟨P,hP,periodicRetainedNormalizedMem432 r a parents P R0 hR0mem hw⟩
    obtain ⟨s,hs⟩:=actualNormalizeRectLift432 (n:=n) H R0 hw
    have hRs:R=shiftRect432 (standardRectLift432 Q) (periodShiftVector432 n (s+k)):=by
      rw [periodShiftAdd432,←shiftRectAdd432,hs,hR0]
    exact Finset.mem_biUnion.mpr ⟨Q,hQ,by
      rw [hRs]
      exact periodicWindowLiftComplete432 x d hSmall Q (s+k) (by rwa [←hRs])⟩
  · intro h
    obtain ⟨Q,hQ,hRwin⟩:=Finset.mem_biUnion.mp h
    obtain ⟨l,hRl,hWin⟩:=periodicWindowLiftUnpack432 x d Q R hRwin
    obtain ⟨P,hP,hPQ⟩:=Finset.mem_biUnion.mp hQ
    obtain ⟨R0,hR0,hw,hNorm⟩:=periodicRetainedNormalizedUnpack432 r a parents P Q hPQ
    obtain ⟨s,hs⟩:=actualNormalizeRectLift432 (n:=n) H R0 hw
    rw [hNorm] at hs
    let k:=l-s
    let t:=periodShiftVector432 n k
    let P1:=shiftRect432 (standardRectLift432 P) t
    have hRk:shiftRect432 R0 t=R:=by
      rw [←hs,shiftRectAdd432,←periodShiftAdd432]
      have he:s+k=l:=by dsimp [k];abel
      rw [he,←hRl]
    have hRet0:retainedPiece (periodicParentLifts432 parents P) rank
      (standardRectLift432 P) R0:=(periodicRetainedLiftsMem432 r a parents P R0).mp hR0
    have hRP:subrect R P1:=by
      rw [←hRk]
      exact (shiftRectSubrect432 _ _ t).mpr (cutPiece_subrect _ _ _ hRet0.2.1)
    have hPWin:=meetsWindowOfSubrect432 _ R P1 hRP hWin
    have hRet:retainedPiece LP rank P1 R:=by
      rw [←hRk]
      exact (actualPeriodicPatchRetainedEq432 r a parents x d D hD hN hlarge P k R0 hPWin).mpr hRet0
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
      ⟨P1,hRet.1,Finset.mem_filter.mpr ⟨hRet.2.1,hRet⟩⟩,hWin⟩

#print axioms actualPeriodicPatchRetainedEq432
#print axioms actualPeriodicPatchRetainPass432
end
end XuGap.ActualRepairRectCuts432
