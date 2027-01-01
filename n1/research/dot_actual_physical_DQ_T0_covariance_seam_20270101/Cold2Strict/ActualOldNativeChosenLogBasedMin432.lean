import ActualOldNativeChosenBasedLogUniformH432
import ActualOldNativeRawPredictorUniformBorel432
import ActualOldAnyBasedMinUniformAngle432
import ActualOldActualFrameHInverseFromUniform432

/-! Any actual chosen based h/c compact-minimizing logarithms
inherit the uniform before-L Hessian cap on the historical
rawSiteOK event, hence their actual completed H is invertible.
The input is the literal global based cost and auxiliary min,
not arbitrary z or an independent determinant assumption. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851
open scoped Matrix BigOperators Matrix.Norms.Operator
set_option maxHeartbeats 1200000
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
local notation "Wb" => actualOldOrderedCompactBasedPair432 U Wt

theorem actualOldNativeChosenLogBasedMin432
    (hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hOK:rawSiteOK432 G U y)
    (h:I→SU2)(c:SU2)
    (hm:∀q,totalCost Wb (fun _=>1/24) h≤totalCost Wb (fun _=>1/24) q)
    (hc:∀q,actualOldCompactMeanAngleCost432 h c≤actualOldCompactMeanAngleCost432 h q):
    let z:FrameVec I:=fun p=>actualOldCompactLogVector432 (c*h p.1) p.2
    ∀q,totalCost Wb (fun _=>1/24) (fun i=>actualFrameExpGroup (fun d=>z (i,d)))≤
      totalCost Wb (fun _=>1/24) q:=by
  let rev:=actualOldNativeRawReverseOrderEquiv432
  have hRev:∀i j o,Wb j i (rev o)=(Wb i j o)⁻¹:=by
    intro i j o
    simp_rw [actualOldNativeRawBasedPairRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn]
    rw [actualOldNativeSharedRawPairReverse432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U y]
    group
  have hSelf:∀i o,Wb i i o=1:=by
    intro i o
    simp_rw [actualOldNativeRawBasedPairRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn]
    rw [actualOldNativeSharedRawPairSelf432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U y]
    group
  have hW:∀i j o,chord (Wb i j o)≤δF:=by
    intro i j o
    rw [actualOldNativeRawBasedPairRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U y i j o σ]
    exact (hOK i j o σ).le
  have hspec:=actualOldNativeRawBorelUniformThresholdSpec432
  obtain ⟨hsm,_,_,hBπ⟩:=hspec.2.2.1 δF hδ hsmall
  have hw:∀o:FrameOrder,0≤(1/24:ℝ):=fun _=>by norm_num
  have hs:(∑o:FrameOrder,(1/24:ℝ))=1:=by norm_num [FrameOrder,Fintype.card_perm]
  have hbound:=actualOldAnyBasedMinUniformAngle432 Wb (fun _=>1/24) hw hs rev hRev (fun _=>rfl) hSelf
    h hm T.r0 δF hδ hsm hW c hc
  have hchord:∀i,chord (c*h i)<2:=fun i=>actualOldCompactChordLtTwoFromAngle432 _
    ((hbound i).trans_lt hBπ)
  let z:FrameVec I:=fun p=>actualOldCompactLogVector432 (c*h p.1) p.2
  have hexp:∀i,actualFrameExpGroup (fun d=>z (i,d))=c*h i:=by
    intro i
    change actualFrameExpGroup (actualOldCompactLogVector432 (c*h i))=c*h i
    exact actualOldCompactLogExp432 (c*h i) (hchord i)
  change ∀q,totalCost Wb (fun _=>1/24) (fun i=>actualFrameExpGroup (fun d=>z (i,d)))≤totalCost Wb (fun _=>1/24) q
  intro q
  rw [show (fun i=>actualFrameExpGroup (fun d=>z (i,d)))=fun i=>c*h i from funext hexp]
  exact (actualOldCompactCostCommonLeft432 Wb (fun _=>1/24) h c).le.trans (hm q)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeChosenLogBasedMin432
