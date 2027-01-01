import ActualOldNativeRawDecodedConnector432
/-! Literal based physical compact minimizer to the historical raw
rooted frame. On the successful actual rawSiteOK event, a global
based minimum gives the same historical rooted frame after left
root-normalization and actual preliminary path dressing, provided
actual rooted uniqueness. This is a pointwise equality, not a
derivative or before-L uniform uniqueness claim. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualFrameRowMinimizer851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualPredictorTrueMean851
open scoped BigOperators
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
noncomputable section
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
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
variable (a:Site M.val→TagA)(U:Config N.val)

/-- The decoder and original member are literally the same lifted
draw. This registration is explicit, not inferred from the use of
the same name or a numerical mean. -/
theorem actualOldNativeRawDecodedConnectorEndpointRead432
    (e:Link M.val)
    (hminL:∀(q:I→SU2),totalCost (actualOldOrderedCompactBasedPair432 U
    (actualOrderedFrameTable (fineCenter step.L step.hL hNM e.1) T.lift (T.order e.1))) (fun _=>1/24)
    (fun i=>actualFrameExpGroup (fun c=>T.z e.1 (i,c)))≤
    totalCost (actualOldOrderedCompactBasedPair432 U
    (actualOrderedFrameTable (fineCenter step.L step.hL hNM e.1) T.lift (T.order e.1))) (fun _=>1/24) q)
    (hminR:∀(q:I→SU2),totalCost (actualOldOrderedCompactBasedPair432 U
    (actualOrderedFrameTable (fineCenter step.L step.hL hNM (advance e.1 e.2)) T.lift (T.order (advance e.1 e.2)))) (fun _=>1/24)
    (fun i=>actualFrameExpGroup (fun c=>T.z (advance e.1 e.2) (i,c)))≤
    totalCost (actualOldOrderedCompactBasedPair432 U
    (actualOrderedFrameTable (fineCenter step.L step.hL hNM (advance e.1 e.2)) T.lift (T.order (advance e.1 e.2)))) (fun _=>1/24) q)
  (hUnique:∀(y:Site M.val),rawSiteOK432 (actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn) U y→∀h k:I→SU2,h T.r0=1→k T.r0=1→
    (∀q,totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) h≤
      totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) q)→
    (∀q,totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) k≤
      totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) q)→h=k)

    (d:ActualFirstVariableOffsetChoice step.L step.J)
    (hm:member e (decode e d)=T.member d)
    (hL:rawSiteOK432 G U e.1)(hR:rawSiteOK432 G U (advance e.1 e.2)):
    rawConnector432 G U a e (decode e d)=
    actualOldNativeBasedLogRootRead432 (hNM:=hNM) T U e.1 (T.member d)*
    signedTransport U (endSigned (fineCenter step.L step.hL hNM e.1)
      (canonicalRoute (actualFirstVariableOffset step.L step.J d))) (List.replicate step.L (.inl e.2))*
    (actualOldNativeBasedLogRootRead432 (hNM:=hNM) T U (advance e.1 e.2) (T.member d))⁻¹:=by
  unfold rawConnector432
  change rawSelectedFrame432 G U a e.1 (member e (decode e d))*
    signedTransport U (endSigned (fineCenter step.L step.hL hNM e.1)
      (canonicalRoute (T.lift (member e (decode e d))))) (List.replicate step.L (.inl e.2))*
    (rawSelectedFrame432 G U a (advance e.1 e.2) (member e (decode e d)))⁻¹=_
  have heL:=actualOldNativeRawSelectedFrameFromBasedLogs432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    a U e.1 (T.z e.1) hminL hL (hUnique e.1 hL) (T.member d)
  have heR:=actualOldNativeRawSelectedFrameFromBasedLogs432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    a U (advance e.1 e.2) (T.z (advance e.1 e.2)) hminR hR
    (hUnique (advance e.1 e.2) hR) (T.member d)
  rw [hm,T.memberLift d,heL,heR]
  unfold actualOldNativeBasedLogRootRead432 rawRoot432
  rw [actualOldNativeSharedRawRootRead432,actualOldNativeSharedRawRootRead432]
  rfl

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawDecodedConnectorEndpointRead432
