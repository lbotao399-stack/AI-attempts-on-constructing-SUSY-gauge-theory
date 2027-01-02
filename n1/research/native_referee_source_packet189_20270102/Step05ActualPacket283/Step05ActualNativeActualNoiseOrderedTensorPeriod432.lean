import Step05ActualNativeActualNoiseCrossPeriodFactors432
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
local instance noiseOrdN(n:ℕ):NeZero (NF n).val:=⟨(NF n).ne_zero⟩
local instance noiseOrdM(n:ℕ):NeZero (MC n).val:=⟨(MC n).ne_zero⟩
local instance noiseOrdDraw:Nonempty (Fin 4 → Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (D:∀n:ℕ,RawTopNativeX0ExpansionData432 (I:=I) (TagA:=TagA) (TagB:=TagB) step n)
variable (δF δQ Cn rad:ℝ)
local notation "G[" n "]"=>rawTopNativeX0ExpansionGeom432 step δF δQ Cn n (D n)
variable (a:∀n:ℕ,Site (MC n).val → TagA)(b:∀n:ℕ,Link (MC n).val → TagB)(hδQ:δQ≤1)
local notation "F[" n "," x "," j "]"=>rawTopNativeFixedJointNoiseTrace432∘rawTopNativeActualNoiseExpansionFactors432 step D δF δQ Cn rad a b hδQ n x j
theorem rawTopNativeActualNoiseOrderedTensorPeriod432(k:ℕ)(q:Fin k → RawTopNativeLiftedAllSlot432)
    (x:LiftVector)(j:Fin 4)
    (lift:I → LiftVector)(hLift:∀n,(D n).T.lift=lift)(hInj:Function.Injective lift)
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)
    (n m P:ℕ)(hN:2*P<(NF n).val)(hM:2*P<(NF m).val)(hC:2*P<(MC n).val)(hD:2*P<(MC m).val)
    (hMemN:∀e:Link (MC n).val,∀d:Fin step.J → Fin 4 → Fin step.L,(D n).mD e ((D n).dD e d)=(D n).T.member d)
    (hMemM:∀e:Link (MC m).val,∀d:Fin step.J → Fin 4 → Fin step.L,(D m).mD e ((D m).dD e d)=(D m).T.member d)
    (hq:∀i t,|rawTopNativeLiftedAllCoordinate432 (q i) t|≤(P:ℤ))
    (hx:∀t,|x t|≤(P:ℤ))(hz:∀t,|rawTopNativeLiftedStepEnd432 x (.inl j) t|≤(P:ℤ))
    (hDesc:∀e:Bool,∀i l:I,∀o:FrameOrder,∀d∈rawTopNativeLiftedPathDescriptors432
         (rawTopNativeNoiseLiftStart432 step (if e then rawTopNativeLiftedStepEnd432 x (.inl j) else x) (lift i))
         (actualOrderedLiftRoute o (lift l-lift i)),∀t,|d.1.1 t|≤(P:ℤ))
    (hLine:∀i:I,∀d∈rawTopNativeLiftedPathDescriptors432 (rawTopNativeNoiseLiftStart432 step x (lift i)) (List.replicate step.L (.inl j)),∀t,|d.1.1 t|≤(P:ℤ))
    (hFn:ContDiffAt ℝ k (F[n,x,j]) 0)(hFm:ContDiffAt ℝ k (F[m,x,j]) 0):
    rawTopNativeJointAllDerivativeTensor432 (NF n) (MC n) (F[n,x,j]) k
      (fun i=>rawTopNativeJointAllPeriodize432 (NF n) (MC n) (q i))=
    rawTopNativeJointAllDerivativeTensor432 (NF m) (MC m) (F[m,x,j]) k
      (fun i=>rawTopNativeJointAllPeriodize432 (NF m) (MC m) (q i)):=by
  let vn:=fun i=>rawTopNativeJointAllBasis432 (NF n) (MC n) (rawTopNativeJointAllPeriodize432 (NF n) (MC n) (q i))
  let vm:=fun i=>rawTopNativeJointAllBasis432 (NF m) (MC m) (rawTopNativeJointAllPeriodize432 (NF m) (MC m) (q i))
  let Pn:=rawTopNativeNumberedParameterCLM432 vn
  let Pm:=rawTopNativeNumberedParameterCLM432 vm
  let e:Link (MC n).val:=(rawTopNativePeriodizeLiftSite432 (n:=(MC n).val) x,j)
  let e':Link (MC m).val:=(rawTopNativePeriodizeLiftSite432 (n:=(MC m).val) x,j)
  have hGoodN:=rawTopNativeActualNoiseBondGoodGerm432 (hNM:=show (NF n).val=step.L*(MC n).val from rfl) (D n).T (D n).aD (D n).mD (D n).dD
    δF δQ Cn (a n) (b n) hδQ e hδ hsmall hQpos
  have hGoodM:=rawTopNativeActualNoiseBondGoodGerm432 (hNM:=show (NF m).val=step.L*(MC m).val from rfl) (D m).T (D m).aD (D m).mD (D m).dD
    δF δQ Cn (a m) (b m) hδQ e' hδ hsmall hQpos
  have hn0:Tendsto Pn (𝓝 (0:Fin k → ℝ)) (𝓝 0):=by
    have h:ContinuousAt Pn (0:Fin k→ℝ):=Pn.continuous.continuousAt
    simpa only [map_zero] using h.tendsto
  have hm0:Tendsto Pm (𝓝 (0:Fin k → ℝ)) (𝓝 0):=by
    have h:ContinuousAt Pm (0:Fin k→ℝ):=Pm.continuous.continuousAt
    simpa only [map_zero] using h.tendsto
  have hGerm:(F[n,x,j])∘Pn=ᶠ[𝓝 (0:Fin k → ℝ)](F[m,x,j])∘Pm:=by
    filter_upwards [hn0.eventually hGoodN,hm0.eventually hGoodM] with t ht hu
    have hSame(s:RawTopNativeLiftedAllSlot432)(hs:∀i,|rawTopNativeLiftedAllCoordinate432 s i|≤(P:ℤ)):
      rawTopNativeJointAllRead432 (NF n) (MC n) (Pn t) (rawTopNativeJointAllPeriodize432 (NF n) (MC n) s)=
        rawTopNativeJointAllRead432 (NF m) (MC m) (Pm t) (rawTopNativeJointAllPeriodize432 (NF m) (MC m) s):=
      (rawTopNativeJointAllNumberedRead432 (NF n) (MC n) q t P hN hC s hq hs).trans
        (rawTopNativeJointAllNumberedRead432 (NF m) (MC m) q t P hM hD s hq hs).symm
    have hFactor:=rawTopNativeActualNoiseExpansionFactorsRead432 step D δF δQ Cn rad a b hδQ n m lift hLift hInj (Pn t) (Pm t) x j hMemN hMemM
      (fun e i l o d hd c=>hSame (.inl (d.1,c)) (hDesc e i l o d hd))
      (fun i d hd c=>hSame (.inl (d.1,c)) (hLine i d hd))
      (fun e c=>hSame (.inr (.inl ((if e then rawTopNativeLiftedStepEnd432 x (.inl j) else x),c))) (by cases e <;> first | exact hx | exact hz))
      (fun c=>hSame (.inr (.inr ((x,j),c))) hx)
      ht.1 ht.2.1 hu.1 hu.2.1 ht.2.2
    exact congrArg rawTopNativeFixedJointNoiseTrace432 hFactor
  exact rawTopNativeCrossPeriodNumberedDerivative432 k (F[n,x,j]) (F[m,x,j]) hFn hFm vn vm hGerm
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualNoiseOrderedTensorPeriod432
