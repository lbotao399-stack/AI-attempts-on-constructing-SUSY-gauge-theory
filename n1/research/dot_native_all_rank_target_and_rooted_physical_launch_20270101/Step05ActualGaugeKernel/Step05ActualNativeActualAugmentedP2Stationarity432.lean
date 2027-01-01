import Step05ActualNativeCompletedQ0Positive432
import Step05ActualNativeP2StationarityReceiver432
import Step05ActualNativeStationaryAugmentedReceiver432
import Step05ActualNativeJointKernelGauge432
import Step05ActualNativeL0GaugeCompletionCore432
import Step05ActualNativeX0RtotGaugeIdentity432
import Step05ActualNativeCompletedGramPositive432
import ActualOldUniformEllWeightedCover432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851 XuGap.ActualPredictorTrueMean851 XuGap.ActualNativeQuaternionChord851
open scoped Matrix BigOperators Matrix.Norms.Operator ContDiff Topology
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

local notation "U0" => (fun (_:Link N.val)=>(1:SU2))
local notation "V" => actualOldPhysicalInsertedField432 U0

local notation "Y" => RawTopOriginalJointTangent432 N M→ℝ
local instance : DecidableEq (RawTopOriginalJointTangent432 N M):=Classical.decEq _


theorem rawTopNativeActualAugmentedP2Stationarity432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (ψ:Site M.val→A→(Fin 3→ℝ))(hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)
    (hcd:0<row.cdfine)(hκ:0<step.κ)
    (hcap:∀i j:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z i j|))
    (hMember:∀e:Link M.val,∀d:Fin step.J→(Fin 4→Fin step.L),member e (decode e d)=T.member d)
    (hParent:∀x:Site N.val,∃!i:I,(G).site (rawTopOriginalJointParent432 N M step x) i=x)
    (B:RawTopPhysicalPotential432 M.val):
    let Q0:=rawTopOriginalQ0432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut
    let LL:=rawTopOriginalL0432 N M G rad step
    let D:=rawTopNativeBondReadMatrix432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
    let β:=fun ec:Link M.val×Fin 3=>B ec.1 ec.2
    let f:=fun p:Y=>rawTopOriginalNativeJointP2_432 N M G rad a b hδQ steps step row cut p B+
      (1/2)*((LL*ᵥp)⬝ᵥ(LL*ᵥp))
    let p:=Q0⁻¹*ᵥ(step.κ • (Dᵀ*ᵥβ))
    Q0*ᵥp=step.κ • (Dᵀ*ᵥβ)∧∀w:Y,
      f w-f p=(1/2)*((w-p)⬝ᵥ(Q0*ᵥ(w-p)))∧(w≠p→f p<f w):=by
  intro Q0 LL D β f p
  have hQ0:Q0.PosDef:=rawTopActualNativeQ0Positive432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ ψ hψ0 hψ he hδ hsmall hQpos
      steps row cut hcd hκ hcap hMember hParent
  have hf(w:Y):f w=rawTopNativeAugmentedEnergy432 Q0 (step.κ • (Dᵀ*ᵥβ)) w+(step.κ/2)*(β⬝ᵥβ):=by
    unfold f
    rw [rawTopNativeP2Expansion432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ ψ hψ0 hψ he hδ hsmall hQpos steps row cut hcd.le hκ.le hcap]
    unfold rawTopNativeAugmentedEnergy432 Q0 rawTopOriginalQ0432
    rw [Matrix.add_mulVec,dotProduct_add,←Matrix.mulVec_mulVec]
    change _ = (1/2)*(w⬝ᵥ(rawTopOriginalNativeJointq432 N M G rad a b hδQ steps step row cut*ᵥw)+w⬝ᵥ(LLᵀ*ᵥ(LL*ᵥw)))-(step.κ • (Dᵀ*ᵥβ))⬝ᵥw+(step.κ/2)*(β⬝ᵥβ)
    have hll:w⬝ᵥ(LLᵀ*ᵥ(LL*ᵥw))=(LL*ᵥw)⬝ᵥ(LL*ᵥw):=by
      rw [Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]
    have hh:β⬝ᵥ(D*ᵥw)=(Dᵀ*ᵥβ)⬝ᵥw:=by rw [Matrix.dotProduct_mulVec,←Matrix.vecMul_transpose Dᵀ β,Matrix.transpose_transpose]
    rw [hll,smul_dotProduct,smul_eq_mul]
    change (1/2)*(w⬝ᵥ(rawTopOriginalNativeJointq432 N M G rad a b hδQ steps step row cut*ᵥw))-step.κ*(β⬝ᵥ(D*ᵥw))+(step.κ/2)*(β⬝ᵥβ)+(1/2)*((LL*ᵥw)⬝ᵥ(LL*ᵥw))=_
    rw [hh]
    ring
  have hs:=rawTopNativeAugmentedStationary432 Q0 (step.κ • (Dᵀ*ᵥβ)) hQ0
  have hu:=rawTopNativeAugmentedUnique432 Q0 (step.κ • (Dᵀ*ᵥβ)) hQ0
  refine ⟨hs.1,?_⟩
  intro w
  refine ⟨?_,?_⟩
  · rw [hf,hf]
    have hh:=hs.2 w
    linarith only [hh]
  · intro hw
    rw [hf,hf]
    exact add_lt_add_left (hu w hw) _

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualAugmentedP2Stationarity432
