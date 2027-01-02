import Step05ActualNativeActualNoiseReferenceRelativeJetCap432
import Step05ActualNativeActualNoiseOrderedTensorCauchy432
import Step05ActualNativeActualNoiseTraceSmoothDirect432
import Step05ActualNativeJointAllNumberedRead432
import Step05ActualNativeNoisePairDescriptorBound432
import Step05ActualNativeActualNoiseBondSupport432
import Step05ActualNativeJointAllDerivativeTensor432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
open XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualFrameCompletedProjector851 XuGap.ActualFrameRowMinimizer851 XuGap.ActualPredictorTrueMean851
open scoped BigOperators ContDiff Topology Matrix.Norms.L2Operator
open Filter
set_option maxHeartbeats 2000000
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (step:ActualOrdinaryHistoryStep)
local notation "NF" n=>rawTopNativeExpandFine432 step n
local notation "MC" n=>rawTopNativeExpandCoarse432 n
local instance noiseUniformJetN(n:ℕ):NeZero (NF n).val:=⟨(NF n).ne_zero⟩
local instance noiseUniformJetM(n:ℕ):NeZero (MC n).val:=⟨(MC n).ne_zero⟩
local instance noiseUniformJetDraw:Nonempty (Fin 4 → Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (D:∀n:ℕ,RawTopNativeX0ExpansionData432 (I:=I) (TagA:=TagA) (TagB:=TagB) step n)
variable (δF δQ Cn rad:ℝ)
local notation "G[" n "]"=>rawTopNativeX0ExpansionGeom432 step δF δQ Cn n (D n)
variable (a:∀n:ℕ,Site (MC n).val → TagA)(b:∀n:ℕ,Link (MC n).val → TagB)(hδQ:δQ≤1)
local notation "F[" n "," x "," j "]"=>rawTopNativeFixedJointNoiseTrace432∘rawTopNativeActualNoiseExpansionFactors432 step D δF δQ Cn rad a b hδQ n x j
local notation "Dsample"=>Fin step.J→(Fin 4→Fin step.L)
local notation "Ssample"=>Dsample→(Fin 3→ℝ)
theorem rawTopNativeActualNoiseUniformReferenceJet432
    (lift:I→LiftVector)(hLift:∀n,(D n).T.lift=lift)(hInj:Function.Injective lift)
    (hδ:0<δF)(hQpos:0<δQ)
    (hMember:∀ᶠ n:ℕ in atTop,∀e:Link (MC n).val,∀d:Fin step.J→Fin 4→Fin step.L,(D n).mD e ((D n).dD e d)=(D n).T.member d)
    (φ:Ssample→(Fin 3→ℝ))(hφ0:φ 0=0)(hφ:ContDiffAt ℝ ⊤ φ 0)
    (hUnique:∀ᶠ v in 𝓝 (0:Ssample),actualOldCompactCenterCondition432 rawTopNativeFixedSampleExp432 rad v (actualFrameExpGroup (φ v))∧
      ∀c:SU2,actualOldCompactCenterCondition432 rawTopNativeFixedSampleExp432 rad v c→c=actualFrameExpGroup (φ v))
    (K:ℕ):
    ∃B:ℝ,0≤B ∧ ∀ᶠ n:ℕ in atTop,∀(x:LiftVector)(j:Fin 4)(k:ℕ),k≤K→
      ‖iteratedFDeriv ℝ k (F[n,x,j]) 0‖≤B:=by
  classical
  obtain ⟨P,hP,hBound⟩:=rawTopNativeNoisePairRelativeBound432 step lift
  obtain ⟨A,hA⟩:=eventually_atTop.mp hMember
  let m:=A+2*P
  have hM:2*P<(MC m).val:=by change 2*P<A+2*P+1;omega
  have hN:2*P<(NF m).val:=by
    change 2*P<step.L*(MC m).val
    exact hM.trans_le (Nat.le_mul_of_pos_left _ step.hL)
  let fm:=fun e:Link (MC m).val=>rawTopNativeFixedJointNoiseTrace432∘rawTopNativeActualNoiseBondFactors432
      (hNM:=rfl) (D m).T (D m).aD (D m).mD (D m).dD δF δQ Cn rad (a m) (b m) hδQ e
  let B:=∑e:Link (MC m).val,∑k:Fin (K+1),‖iteratedFDeriv ℝ k.val (fm e) 0‖
  refine ⟨B,by unfold B;positivity,?_⟩
  filter_upwards [hMember] with n hMemN
  intro x j k hk
  have hFm:ContDiffAt ℝ k (F[m,x,j]) 0:=
    (rawTopNativeActualNoiseTraceSmoothDirect432 (hNM:=rfl) (D m).T (D m).aD (D m).mD (D m).dD δF δQ Cn φ hφ0 hφ rad hUnique (a m) (b m) hδQ hδ hQpos (rawTopNativePeriodizeLiftSite432 (n:=(MC m).val) x,j)).of_le (by simp)
  have h:=rawTopNativeActualNoiseReferenceRelativeJetCap432 step D δF δQ Cn rad a b hδQ k x j lift hLift hInj hδ hQpos n m P hN hM hMemN (hA m (by unfold m;omega)) hP (hBound x j).1 (hBound x j).2 hFm
  refine h.trans ?_
  let e:Link (MC m).val:=(rawTopNativePeriodizeLiftSite432 (n:=(MC m).val) x,j)
  let r:Fin (K+1):=⟨k,by omega⟩
  have h1:‖iteratedFDeriv ℝ r.val (fm e) 0‖≤∑t:Fin (K+1),‖iteratedFDeriv ℝ t.val (fm e) 0‖:=
    Finset.single_le_sum (f:=fun t:Fin (K+1)=>‖iteratedFDeriv ℝ t.val (fm e) 0‖) (fun _ _=>norm_nonneg _) (Finset.mem_univ r)
  have h2:(∑t:Fin (K+1),‖iteratedFDeriv ℝ t.val (fm e) 0‖)≤B:=
    Finset.single_le_sum (f:=fun e:Link (MC m).val=>∑t:Fin (K+1),‖iteratedFDeriv ℝ t.val (fm e) 0‖) (fun _ _=>Finset.sum_nonneg (fun _ _=>norm_nonneg _)) (Finset.mem_univ e)
  exact h1.trans h2

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualNoiseUniformReferenceJet432
