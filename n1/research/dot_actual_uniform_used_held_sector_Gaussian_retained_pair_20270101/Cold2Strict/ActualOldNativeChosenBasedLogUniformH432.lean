import ActualOldNativeBasedHCloseUniform432
import ActualOldNativeRawSiteOKUniformUnique432
import ActualOldAnyBasedMinUniformAngle432
import ActualOldActualFrameHInverseFromUniform432

/-! Any actual chosen based h/c compact-minimizing logarithms
inherit the uniform before-L Hessian cap on the historical
rawSiteOK event, hence their actual completed H is invertible.
The input is the literal global based cost and auxiliary min,
not arbitrary z or an independent determinant assumption. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851
open scoped Matrix BigOperators Matrix.Norms.Operator
set_option maxHeartbeats 500000
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {n:ℕ}[NeZero n]
variable (U:Config n)(r:Site n)(lift:I→LiftVector)(ord:FrameOrder)(r0:I)(δF:ℝ)
local notation "Wt" => actualOrderedFrameTable r lift ord
local notation "Wb" => actualOldOrderedCompactBasedPair432 U Wt
include r0
theorem actualOldNativeChosenBasedLogUniformH432
    (hδ:0≤δF)(ρ:ℝ)(hsm:3*δF<1)(hερ:δF<ρ)
    (hBρ:actualOldNativeUniformLogBound432 δF<ρ)(hBπ:actualOldNativeUniformLogBound432 δF<Real.pi)
    (hcap:∀A:ActualOldBasedMatrixBank432 I,∀z:FrameVec I,
      ‖A-actualOldBasedFlatBank432 (I:=I)‖<ρ→‖z‖<ρ→‖actualOldBasedJacobian432 A z-frameH0‖≤1/2)
    (hRev:∀i j o,Wb j i (actualOldNativeRawReverseOrderEquiv432 o)=(Wb i j o)⁻¹)
    (hSelf:∀i o,Wb i i o=1)(hW:∀i j o,chord (Wb i j o)≤δF)
    (h:I→SU2)(c:SU2)
    (hm:∀q,totalCost Wb (fun _=>1/24) h≤totalCost Wb (fun _=>1/24) q)
    (hc:∀q,actualOldCompactMeanAngleCost432 h c≤actualOldCompactMeanAngleCost432 h q):
    let z:FrameVec I:=fun p=>actualOldCompactLogVector432 (c*h p.1) p.2
    (∀p:FrameSlot I,|z p|≤actualOldNativeUniformLogBound432 δF)∧
    actualFrameY U Wt 0 z=0∧
    IsUnit (actualFrameJacobian U Wt 0 z).det∧
    ‖(actualFrameJacobian U Wt 0 z)⁻¹‖≤2:=by
  let rev:=actualOldNativeRawReverseOrderEquiv432
  have hw:∀o:FrameOrder,0≤(1/24:ℝ):=fun _=>by norm_num
  have hs:(∑o:FrameOrder,(1/24:ℝ))=1:=by norm_num [FrameOrder,Fintype.card_perm]
  have hbound:=actualOldAnyBasedMinUniformAngle432 Wb (fun _=>1/24) hw hs rev hRev (fun _=>rfl) hSelf
    h hm r0 δF hδ hsm hW c hc
  have hchord:∀i,chord (c*h i)<2:=fun i=>actualOldCompactChordLtTwoFromAngle432 _
    ((hbound i).trans_lt hBπ)
  let z:FrameVec I:=fun p=>actualOldCompactLogVector432 (c*h p.1) p.2
  have hzB:∀p:FrameSlot I,|z p|≤actualOldNativeUniformLogBound432 δF:=fun p=>
    (actualOldCompactLogCoordLeAngle432 (c*h p.1) (hchord p.1) p.2).trans (hbound p.1)
  have hexp:∀i,actualFrameExpGroup (fun d=>z (i,d))=c*h i:=by
    intro i
    change actualFrameExpGroup (actualOldCompactLogVector432 (c*h i))=c*h i
    exact actualOldCompactLogExp432 (c*h i) (hchord i)
  have hz0:∀d:Fin 3,∑i:I,z (i,d)=0:=fun d=>actualOldCompactMeanAngleZero432 h c hc hchord d
  have hzmin:∀h':I→SU2,totalCost Wb (fun _=>1/24)
    (fun i=>actualFrameExpGroup (fun d=>z (i,d)))≤totalCost Wb (fun _=>1/24) h':=by
    intro h'
    rw [show (fun i=>actualFrameExpGroup (fun d=>z (i,d)))=fun i=>c*h i from funext hexp]
    exact (actualOldCompactCostCommonLeft432 Wb (fun _=>1/24) h c).le.trans (hm h')
  have hY:=actualOldCompactMinStationaryFromLogs432 U r lift ord z hzmin hz0
  have hb:0≤actualOldNativeUniformLogBound432 δF:=actualOldNativeUniformLogBoundNonneg432 δF hδ
  have hzn:‖z‖≤actualOldNativeUniformLogBound432 δF:=(pi_norm_le_iff_of_nonneg hb).2 hzB
  have hH:=actualOldNativeBasedHCloseUniform432 U r lift ord δF z hδ ρ hερ (hzn.trans_lt hBρ) hcap hW
  exact ⟨hzB,hY,hH.2⟩
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeChosenBasedLogUniformH432
