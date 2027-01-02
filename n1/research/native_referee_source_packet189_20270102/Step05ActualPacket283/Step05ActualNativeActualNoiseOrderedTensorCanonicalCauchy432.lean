import Step05ActualNativeActualNoiseOrderedTensorCauchy432
import Step05ActualNativeActualNoiseTensorPoint432
import Step05ActualNativeJointAllNumberedRead432
import Step05ActualNativeNoisePairDescriptorBound432
import Step05ActualNativeActualNoiseBondSupport432
import Step05ActualNativeActualNoiseTensorSemantic432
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
local instance noiseCanonCauchyN(n:ℕ):NeZero (NF n).val:=⟨(NF n).ne_zero⟩
local instance noiseCanonCauchyM(n:ℕ):NeZero (MC n).val:=⟨(MC n).ne_zero⟩
local instance noiseCanonCauchyDraw:Nonempty (Fin 4 → Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (D:∀n:ℕ,RawTopNativeX0ExpansionData432 (I:=I) (TagA:=TagA) (TagB:=TagB) step n)
variable (δF δQ Cn rad:ℝ)
local notation "G[" n "]"=>rawTopNativeX0ExpansionGeom432 step δF δQ Cn n (D n)
variable (a:∀n:ℕ,Site (MC n).val → TagA)(b:∀n:ℕ,Link (MC n).val → TagB)(hδQ:δQ≤1)
local notation "F[" n "," x "," j "]"=>rawTopNativeFixedJointNoiseTrace432∘rawTopNativeActualNoiseExpansionFactors432 step D δF δQ Cn rad a b hδQ n x j
local notation "Dsample"=>Fin step.J→(Fin 4→Fin step.L)
local notation "Ssample"=>Dsample→(Fin 3→ℝ)
theorem rawTopNativeActualNoiseOrderedTensorCanonicalCauchy432(k:ℕ)(q:Fin k → RawTopNativeLiftedAllSlot432)
    (x:LiftVector)(j:Fin 4)
    (lift:I → LiftVector)(hLift:∀n,(D n).T.lift=lift)(hInj:Function.Injective lift)
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)(K:ℕ)
    (hCert:∀ᶠ n:ℕ in atTop,RawTopNativeX0ExpansionCert432 step δF δQ Cn rad n (D n) K)
    (ψ:ActualOldBasedMatrixBank432 I→FrameVec I)(h0:ψ actualOldBasedFlatBank432=0)
    (hψ:ContDiffAt ℝ ⊤ ψ actualOldBasedFlatBank432)
    (hUniq:∀ᶠ p in 𝓝 ((actualOldBasedFlatBank432 (I:=I)),(0:FrameVec I)),actualOldBasedFrameY432 p.1 p.2=0↔ψ p.1=p.2)
    (φ:Ssample→(Fin 3→ℝ))(hφ0:φ 0=0)(hφ:ContDiffAt ℝ ⊤ φ 0)
    (hUnique:∀ᶠ v in 𝓝 (0:Ssample),actualOldCompactCenterCondition432 rawTopNativeFixedSampleExp432 rad v (actualFrameExpGroup (φ v))∧
      ∀c:SU2,actualOldCompactCenterCondition432 rawTopNativeFixedSampleExp432 rad v c→c=actualFrameExpGroup (φ v))
    (P:ℕ)(hP:∀i t,|lift i t|≤(P:ℤ)):
    CauchySeq (fun n:ℕ=>rawTopNativeJointAllDerivativeTensor432 (NF n) (MC n) (F[n,x,j]) k
      (fun i=>rawTopNativeJointAllPeriodize432 (NF n) (MC n) (q i))):=by
  apply rawTopNativeActualNoiseOrderedTensorCauchy432 step D δF δQ Cn rad a b hδQ k q x j lift hLift hInj hδ hsmall hQpos K hCert
  apply Eventually.of_forall
  intro n
  have hPt:=rawTopNativeActualNoiseTensorPoint432 (hNM:=rfl) (D n).T (D n).aD (D n).mD (D n).dD δF δQ Cn ψ h0 hψ hUniq hδ hsmall hQpos hδQ
    P (fun i t=>by rw [hLift n];exact hP i t) φ hφ0 hφ rad hUnique (a n) (b n) (rawTopNativePeriodizeLiftSite432 (n:=(MC n).val) x,j)
  exact hPt.1.of_le (by simp)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualNoiseOrderedTensorCanonicalCauchy432
