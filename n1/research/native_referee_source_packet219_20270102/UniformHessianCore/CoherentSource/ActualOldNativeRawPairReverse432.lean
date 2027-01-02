import ActualOldNativeRawBasedMinUnique432
import ActualOldOrderedFrameRouteCertificate432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualRepairCompatiblePair851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 800000
def actualOldNativeRawReverseOrderEquiv432:FrameOrder≃FrameOrder where
  toFun:=actualReverseOrder
  invFun:=actualReverseOrder
  left_inv:=by intro p;ext i;fin_cases i <;> simp [actualReverseOrder]
  right_inv:=by intro p;ext i;fin_cases i <;> simp [actualReverseOrder]

variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn

/-- Reverse the SAME ordered raw list, not a chosen alternate periodic path. -/
theorem actualOldNativeSharedRawPairReverse432(U:Config N.val)(y:Site M.val)(i j:I)(o:FrameOrder):
    rawPair432 G U y j i (actualOldNativeRawReverseOrderEquiv432 o)=(rawPair432 G U y i j o)⁻¹:=by
  let W:=actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift (T.order y)
  let C:=actualOrderedFrameRouteCertificate (fineCenter step.L step.hL hNM y) T.lift (T.order y)
  change signedTransport U (W.site j) (W.pair j i (actualOldNativeRawReverseOrderEquiv432 o))=
    (signedTransport U (W.site i) (W.pair i j o))⁻¹
  have hrev:actualOldNativeRawReverseOrderEquiv432 o=C.reversePair o:=rfl
  rw [hrev,C.reversePaths,←C.pairEnds i j o,actualGaugeReverseTransport]

theorem actualOldNativeSharedRawPairSelf432(U:Config N.val)(y:Site M.val)(i:I)(o:FrameOrder):
    rawPair432 G U y i i o=1:=by
  change signedTransport U _ (actualOrderedLiftRoute o (T.lift i-T.lift i))=1
  rw [sub_self,actualOrderedRouteSelf]
  rfl
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSharedRawPairReverse432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSharedRawPairSelf432
