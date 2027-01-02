import ActualOldNativeSharedRawFullNativeKeyCard432
import ActualOldNativeLiteralT0RawGeometry432
import ActualOldNativeSharpNoiseBeforeL432
/-! Actual literal complete T0: all-state likelihood read radius fixed
before L and periods. Actual lift bound is intrinsic, no supplied hLift. -/
namespace Step17Source.Occupied.Marked
noncomputable section
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualFrameCompletedProjector851
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
local instance : Nonempty (ActualOldNativeT0BondTag432 step.L step.J):=actualOldNativeT0BondTagNonempty432 step.L step.J step.hL
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (order:Site M.val→FrameOrder)(zz:Site M.val→FrameVec (ActualOldNativeT0Label432 step.L step.J))(δF δQ Cn:ℝ)
local notation "T" => (actualOldNativeLiteralT0432 step.L step.J hNM order zz)
local notation "G" => (actualOldNativeLiteralT0RawGeometry432 (hNM:=hNM) order zz δF δQ Cn)
local notation "D" => (2*(1+8*(step.J+3))+3)
include order zz δF δQ Cn

theorem actualOldNativeLiteralT0FullReadRadius432
    (key:ActualOldNativeReverseLikelihoodKey432 M.val):
    actualOldNativeRawFullLikelihoodKeyReads432 (actualOldNativeLiteralT0RawGeometry432 (hNM:=hNM) order zz δF δQ Cn) key⊆
      actualOldFineParentWeakSet432 (N:=N) step.L key.1 D:=by
  have hr:=actualOldNativeSharedRawFullNativeKeyRadius432 (hNM:=hNM) T
    (fun (_:Site M.val) (a:ActualOldNativeT0AxialTag432 step.L step.J)=>a) (fun (_:Link M.val) (b:ActualOldNativeT0BondTag432 step.L step.J)=>b.val)
    (fun (_:Link M.val)=>actualOldNativeT0BondDecode432 step.L step.J) δF δQ Cn key
      ((step.J+3)*step.L) (actualOldNativeT0LiftBounds432 step.L step.J)
  rw [(actualOldNativeSharpNoiseBeforeL432 step.J step.L step.hL).2.1] at hr
  exact hr

theorem actualOldNativeLiteralT0FullReadCard432
    (key:ActualOldNativeReverseLikelihoodKey432 M.val):
    (actualOldNativeRawFullLikelihoodKeyReads432 (actualOldNativeLiteralT0RawGeometry432 (hNM:=hNM) order zz δF δQ Cn) key).card≤(2*D+1)^4*(4*step.L^4):=
  (Finset.card_le_card (actualOldNativeLiteralT0FullReadRadius432 (hNM:=hNM) order zz δF δQ Cn key)).trans
    (actualOldNativeRawFullReadBallCard432 N M step.L step.hL hNM key.1 D)

theorem actualOldNativeLiteralT0FullReadLocal432
    (U V:Config N.val)(a:Site M.val→ActualOldNativeT0AxialTag432 step.L step.J)(b:Link M.val→ActualOldNativeT0BondTag432 step.L step.J)(key:ActualOldNativeReverseLikelihoodKey432 M.val)
    (hl:∀f∈actualOldFineParentWeakSet432 (N:=N) step.L key.1 D,U f=V f):
    actualOldNativeRawReverseLikelihoodKey432 (actualOldNativeLiteralT0RawGeometry432 (hNM:=hNM) order zz δF δQ Cn) U a b key=actualOldNativeRawReverseLikelihoodKey432 (actualOldNativeLiteralT0RawGeometry432 (hNM:=hNM) order zz δF δQ Cn) V a b key:=
  actualOldNativeRawFullLikelihoodKeyLocal432 G U V a b key
    (fun f hf=>hl f (actualOldNativeLiteralT0FullReadRadius432 (hNM:=hNM) order zz δF δQ Cn key hf))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralT0FullReadRadius432
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralT0FullReadCard432
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralT0FullReadLocal432
