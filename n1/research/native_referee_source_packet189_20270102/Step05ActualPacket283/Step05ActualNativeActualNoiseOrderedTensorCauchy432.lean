import Step05ActualNativeActualNoiseOrderedTensorPeriod432
import Step05ActualNativeJointAllNumberedRead432
import Step05ActualNativeNoisePairDescriptorBound432
import Step05ActualNativeActualNoiseBondSupport432
import Step05ActualNativeActualNoiseTensorSemantic432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
open XuGap.ActualOldReverseRawTaggedPredictor432
open scoped BigOperators ContDiff Topology
open Filter
set_option maxHeartbeats 2000000
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (step:ActualOrdinaryHistoryStep)
local notation "NF" n=>rawTopNativeExpandFine432 step n
local notation "MC" n=>rawTopNativeExpandCoarse432 n
local instance noiseCauchyN(n:ℕ):NeZero (NF n).val:=⟨(NF n).ne_zero⟩
local instance noiseCauchyM(n:ℕ):NeZero (MC n).val:=⟨(MC n).ne_zero⟩
local instance noiseCauchyDraw:Nonempty (Fin 4 → Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (D:∀n:ℕ,RawTopNativeX0ExpansionData432 (I:=I) (TagA:=TagA) (TagB:=TagB) step n)
variable (δF δQ Cn rad:ℝ)
local notation "G[" n "]"=>rawTopNativeX0ExpansionGeom432 step δF δQ Cn n (D n)
variable (a:∀n:ℕ,Site (MC n).val → TagA)(b:∀n:ℕ,Link (MC n).val → TagB)(hδQ:δQ≤1)
local notation "F[" n "," x "," j "]"=>rawTopNativeFixedJointNoiseTrace432∘rawTopNativeActualNoiseExpansionFactors432 step D δF δQ Cn rad a b hδQ n x j
theorem rawTopNativeActualNoiseOrderedTensorCauchy432(k:ℕ)(q:Fin k → RawTopNativeLiftedAllSlot432)
    (x:LiftVector)(j:Fin 4)
    (lift:I → LiftVector)(hLift:∀n,(D n).T.lift=lift)(hInj:Function.Injective lift)
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)(K:ℕ)
    (hCert:∀ᶠ n:ℕ in atTop,RawTopNativeX0ExpansionCert432 step δF δQ Cn rad n (D n) K)
    (hSmooth:∀ᶠ n:ℕ in atTop,ContDiffAt ℝ k (F[n,x,j]) 0):
    CauchySeq (fun n:ℕ=>rawTopNativeJointAllDerivativeTensor432 (NF n) (MC n) (F[n,x,j]) k
      (fun i=>rawTopNativeJointAllPeriodize432 (NF n) (MC n) (q i))):=by
  let q0:Fin k→RawTopNativeLiftedJetSlot432:=fun i=>((rawTopNativeLiftedAllCoordinate432 (q i),0),0)
  obtain ⟨P,hq,hDesc,hLine⟩:=rawTopNativeNoisePairDescriptorBound432 step lift x j q0
  obtain ⟨Q,hQ⟩:=rawTopNativeLiftedCoordinateListBound432 [x,rawTopNativeLiftedStepEnd432 x (.inl j)]
  let R:=P+Q
  have hPR:(P:ℤ)≤(R:ℤ):=by unfold R;exact_mod_cast (show P≤P+Q by omega)
  have hQR:(Q:ℤ)≤(R:ℤ):=by unfold R;exact_mod_cast (show Q≤P+Q by omega)
  obtain ⟨A,hA⟩:=eventually_atTop.mp (hCert.and hSmooth)
  rw [Metric.cauchySeq_iff]
  intro ε hε
  refine ⟨A+2*R,?_⟩
  intro n hn m hm
  have hcN:2*R<(MC n).val:=by change 2*R<n+1;omega
  have hcM:2*R<(MC m).val:=by change 2*R<m+1;omega
  have hFineN:2*R<(NF n).val:=by
    change 2*R<step.L*(MC n).val
    exact hcN.trans_le (Nat.le_mul_of_pos_left _ step.hL)
  have hFineM:2*R<(NF m).val:=by
    change 2*R<step.L*(MC m).val
    exact hcM.trans_le (Nat.le_mul_of_pos_left _ step.hL)
  have hN:=hA n (by omega)
  have hM:=hA m (by omega)
  have he:=rawTopNativeActualNoiseOrderedTensorPeriod432 step D δF δQ Cn rad a b hδQ k q x j lift hLift hInj hδ hsmall hQpos
    n m R hFineN hFineM hcN hcM hN.1.member hM.1.member
    (fun i t=>(hq i t).trans hPR) (fun t=>(hQ x (by simp) t).trans hQR)
    (fun t=>(hQ _ (by simp) t).trans hQR)
    (fun e i l o d hd t=>(hDesc e i l o d hd t).trans hPR)
    (fun i d hd t=>(hLine i d hd t).trans hPR) hN.2 hM.2
  rw [he,dist_self]
  exact hε
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualNoiseOrderedTensorCauchy432
