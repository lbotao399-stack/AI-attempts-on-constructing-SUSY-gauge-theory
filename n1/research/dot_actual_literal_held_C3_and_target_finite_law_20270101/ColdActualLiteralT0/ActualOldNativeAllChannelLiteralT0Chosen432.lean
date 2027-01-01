import ActualOldNativeAllChannelLiteralT0432
import ActualOldCompactMeanMinNoCutLocusRebound432
/-! Native original shared physical stationary table registration: every
signed channel is fit once at the literal signed copy of the same V. The
actual original compact Borel minimizer supplies its stationary log and
mean-zero condition, not an independent Hessian or derivative callback.
This proves native physical stationarity even for rough copied fields;
nonzero mean for rough configurations is not inferred. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualReplicaPlaquette851 XuGap.ActualFrameRowMinimizer851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualNativeCurvatureChord851
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 300000
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
local notation "I"=>ActualOldNativeT0Label432 step.L step.J
variable (order:Site M.val→FrameOrder)(V:Config M.val)
local notation "T"=>actualOldNativeAllChannelLiteralT0432 (N:=N) (M:=M) (step:=step) (hNM:=hNM) order
local notation "Us" h=>actualOldNativeAffineSignedField432 (centeredReplica (n:=N.val) step.L V) h
local notation "Tc" h=>actualOldNativeAffineChosenTable432 (step:=step) (hNM:=hNM) T V h

theorem actualOldNativeAllChannelLiteralT0Chosen432(h:H)(y:Site M.val):
    let root:=fineCenter step.L step.hL hNM y
    let routes:=actualOrderedFrameTable root (T h).lift ((T h).order y)
    (∀q:I→SU2,totalCost (actualOldOrderedCompactBasedPair432 (Us h) routes)
      (fun _=>1/24) (fun i=>actualFrameExpGroup (fun c=>(Tc h).z y (i,c)))≤
      totalCost (actualOldOrderedCompactBasedPair432 (Us h) routes) (fun _=>1/24) q) ∧
    (∀c:Fin 3,∑i:I,(Tc h).z y (i,c)=0) ∧
    actualFrameY (Us h) routes 0 ((Tc h).z y)=0:=by
  dsimp only
  let U:=Us h
  let B:=actualOldNativeSameBorelFrameBank432 (step:=step) (hNM:=hNM) (T h) y
  let z:FrameVec I:=(Tc h).z y
  have hz:∀i c,z (i,c)=actualOldCompactLogVector432 (B.c (B.h U)*B.h U i) c:=fun _ _=>rfl
  have hc:=B.cmin (B.h U)
  have hcut:=actualOldCompactMeanMinChordLtTwo432 (B.h U) (B.c (B.h U)) hc
  have hzero:∀c:Fin 3,∑i:I,z (i,c)=0:=by
    intro c
    simp_rw [hz]
    exact actualOldCompactMeanAngleZero432 (B.h U) (B.c (B.h U)) hc hcut c
  have hexp:∀i,actualFrameExpGroup (fun c=>z (i,c))=B.c (B.h U)*B.h U i:=by
    intro i
    change actualFrameExpGroup (actualOldCompactLogVector432 (B.c (B.h U)*B.h U i))=_
    exact actualOldCompactLogExp432 _ (hcut i)
  have hmin:∀q:I→SU2,totalCost (actualOldOrderedCompactBasedPair432 U
    (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) (T h).lift ((T h).order y)))
    (fun _=>1/24) (fun i=>actualFrameExpGroup (fun c=>z (i,c)))≤
    totalCost (actualOldOrderedCompactBasedPair432 U
    (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) (T h).lift ((T h).order y)))
    (fun _=>1/24) q:=by
      intro q
      simp_rw [hexp]
      rw [actualOldCompactCostCommonLeft432]
      exact B.hmin U q
  exact ⟨hmin,hzero,actualOldCompactMinStationaryFromLogs432 U _ _ _ z hmin hzero⟩

theorem actualOldNativeAllChannelLiteralT0ChosenLift432(h:H)(i:I)(k:Fin 4):
    |(Tc h).lift i k|≤(actualOldNativeT0Radius432 step.L step.J:ℤ):=
  actualOldNativeAllChannelLiteralT0Lift432 (step:=step) (hNM:=hNM) order h i k

theorem actualOldNativeAllChannelLiteralT0ChosenMember432(h:H)(d:ActualFirstVariableOffsetChoice step.L step.J):
    (actualOldNativeT0BondDecode432 step.L step.J d).val=(Tc h).member d:=rfl
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelLiteralT0Chosen432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelLiteralT0ChosenLift432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelLiteralT0ChosenMember432
