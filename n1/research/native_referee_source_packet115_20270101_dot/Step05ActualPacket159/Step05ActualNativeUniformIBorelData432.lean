import ActualOldNativeJointSameBorelWeakGiven432
import Step05ActualNativeUniformIBasedStationaryUnique432
import Step05ActualNativeUniformIVerticalLower432
/-! Actual same chosen Borel frame weak finite bank enters a fixed
ambient local uniqueness chart at radius chosen before physical volume. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativePathJetPrice851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualFrameRowMinimizer851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualRepairCompactAngle851
open scoped Matrix BigOperators Matrix.Norms.Operator ContDiff
open Filter Topology
set_option maxHeartbeats 2000000
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
local notation "F"=>ActualOldBasedMatrixBank432 I
local notation "Z"=>FrameVec I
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
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn

/-! Same original actual weak physical selected log is stationary in
the cardinal-uniform completed ambient chart. This exact data cap
does not depend on any chosen fixed-I IFT radius. -/
include axialDecode member decode δF δQ Cn in
theorem rawTopNativeActualWeakBorelData432 (y:Site M.val)(U:Config N.val)(ε:ℝ)
    (hε:0≤ε)(hεδ:ε<δF)(hεu:ε≤actualOldNativeUniformDeltaF432)
    (hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hW:∀σ:FrameOrder,∀i j o,chord (actualOldOrderedCompactBasedPair432 U
      (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift σ) i j o)≤ε):
    ‖actualOldNativePhysicalBasedBank432 (hNM:=hNM) T y U-actualOldBasedFlatBank432‖≤ε∧
      ‖actualOldNativeSameBorelFrameRead432 (hNM:=hNM) T U y‖≤3*actualOldNativeUniformLogBound432 ε∧
      actualOldBasedFrameY432 (actualOldNativePhysicalBasedBank432 (hNM:=hNM) T y U)
        (actualOldNativeSameBorelFrameRead432 (hNM:=hNM) T U y)=0∧rawSiteOK432 G U y:=by
  have hA:=actualOldBasedPhysicalBankNorm432 U (fineCenter step.L step.hL hNM y) T.lift (T.order y) ε hε (hW (T.order y))
  have hOK:rawSiteOK432 G U y:=by
    intro i j o σ
    rw [←actualOldNativeRawBasedPairRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U y i j o σ]
    exact (hW σ i j o).trans_lt hεδ
  have hW':∀i j o,chord (actualOldOrderedCompactBasedPair432 (actualOldLocalGaugeField432 (fun _=>1) U)
    (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift (T.order y)) i j o)≤ε:=by
    have he:actualOldLocalGaugeField432 (fun _=>1) U=U:=by funext e;simp [actualOldLocalGaugeField432]
    rw [he];exact hW (T.order y)
  have hcap:=actualOldSameBorelWeakLogCap432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    (fun _=>1) U y ε hε hεu hW'
  rw [actualOldNativeFrameLogGaugeOne432] at hcap
  let B:=actualOldNativeSameBorelFrameBank432 (hNM:=hNM) T y
  have hh:=actualOldNativeChosenLogUniformH432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U y
    (hε.trans hεδ.le) hsmall hOK (B.h U) (B.c (B.h U)) (B.hmin U) (B.cmin (B.h U))
  exact ⟨hA,hcap,(actualOldBasedFrameYPhysical432 U (fineCenter step.L step.hL hNM y) T.lift (T.order y)
    (actualOldNativeSameBorelFrameRead432 (hNM:=hNM) T U y)).trans hh.2.1,hOK⟩

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualWeakBorelData432
