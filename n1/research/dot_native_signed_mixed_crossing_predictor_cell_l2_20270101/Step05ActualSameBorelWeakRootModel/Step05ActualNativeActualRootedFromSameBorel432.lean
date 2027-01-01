import Step05ActualNativeBasedPhysicalUniformReentry432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851
open scoped Matrix BigOperators Matrix.Norms.L2Operator ContDiff Topology
open Filter
set_option maxHeartbeats 600000
noncomputable section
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
variable (U:Config N.val)(y:Site M.val)
local notation "r" => fineCenter step.L step.hL hNM y
local notation "σ" => T.order y
local notation "Wt" => actualOrderedFrameTable r T.lift σ
local notation "A" => ActualFrameInput N.val
local notation "Ut" => actualOldPhysicalInsertedField432 U

/-! Pointwise true actual rooted group from the SAME original Borel
based logs, at arbitrary selected weak U. This is the exact raw
minimizer rebind needed for off-flat two-stage selected predictor. -/
theorem rawTopNativeActualRootedFromSameBorel432(U0:Config N.val)(z:FrameVec I)
    (hz:z=actualOldNativeSameBorelFrameRead432 (hNM:=hNM) T U0 y)
    (hOK:rawSiteOK432 G U0 y)(hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(i:I):
    rawRootedMin432 G U0 y i=
      (actualFrameExpGroup (fun c=>z (T.r0,c)))⁻¹*actualFrameExpGroup (fun c=>z (i,c))*
      signedTransport U0 r (actualOrderedLiftRoute σ (T.lift i)):=by
  let B:=actualOldNativeSameBorelFrameBank432 (hNM:=hNM) T y
  have hspec:=actualOldNativeRawBorelUniformThresholdSpec432
  obtain ⟨hsm,hερ,hBρ,hBπ⟩:=hspec.2.2.1 δF hδ hsmall
  have hu:=actualOldNativeRawSiteOKUniformUnique432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    U0 y hδ actualOldNativeRawBorelUniformRadius432 hερ hsm hBρ hBπ (hspec.2.2.2 I) hOK
  have hmin:=actualOldNativeChosenLogBasedMin432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    U0 y hδ hsmall hOK (B.h U0) (B.c (B.h U0)) (B.hmin U0) (B.cmin (B.h U0))
  let aa:Site M.val→TagA:=fun _=>Classical.choice inferInstance
  have hmin':∀q,totalCost (actualOldOrderedCompactBasedPair432 U0 Wt) (fun _=>1/24)
        (fun i=>actualFrameExpGroup (fun c=>z (i,c)))≤
      totalCost (actualOldOrderedCompactBasedPair432 U0 Wt) (fun _=>1/24) q:=by
    rw [hz]
    exact hmin
  have hread:=actualOldNativeRawSelectedFrameFromBasedLogs432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    aa U0 y z hmin' hOK hu i
  rw [show rawSelectedFrame432 G U0 aa y i=rawRootedMin432 G U0 y i from by simp [rawSelectedFrame432,hOK]] at hread
  rw [actualOldFrameExpGroupNegInv432] at hread
  rw [hread]
  unfold rawRoot432
  rw [actualOldNativeSharedRawRootRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn]
  rfl

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualRootedFromSameBorel432
