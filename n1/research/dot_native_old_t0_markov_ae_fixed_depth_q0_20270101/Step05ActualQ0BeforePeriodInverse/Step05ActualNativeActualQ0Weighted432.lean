import Step05ActualNativeActualP2ReadWeighted432
import Step05ActualNativeActualL0Weighted432
import Step05ActualNativeJointGramPSD432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851 XuGap.ActualPredictorTrueMean851 XuGap.ActualNativeQuaternionChord851
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaPlaquette851
open XuGap.ActualNativeAdditiveAxialCurl851
open XuGap.ActualNativeInverseShell851
open XuGap.ActualResolventExponential851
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
local notation "A" => ActualFrameInput N.val
local notation "Ut" => actualOldPhysicalInsertedField432 U

local notation "U0" => (fun (_:Link N.val)=>(1:SU2))
local notation "V" => actualOldPhysicalInsertedField432 U0

local notation "Y" => RawTopOriginalJointTangent432 N M→ℝ
local instance actualq0weightedMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local instance : DecidableEq (RawTopOriginalJointTangent432 N M):=Classical.decEq _


/-! Constants depend only on the original single stage and fixed
registered patch roster, never coarse period M. -/
def rawTopNativeL0WeightRate432(step:ActualOrdinaryHistoryStep):ℝ:=
  let m:=((step.L:ℝ)⁻¹)^2
  let B:=144*(Real.exp 1)^2+m
  splitRate 1 (1+B/20) ((20-m)/20)/2

def rawTopNativeL0WeightCap432(step:ActualOrdinaryHistoryStep)(S K cardI:ℕ):ℝ:=
  let m:=((step.L:ℝ)⁻¹)^2
  let B:=144*(Real.exp 1)^2+m
  let W:=1+B/20
  let q:=(20-m)/20
  let η:=splitRate 1 W q/2
  let CT:=m*((20:ℝ)⁻¹*splitConstant 1 W q)
  let KT:=CT*3*(step.L:ℝ)^4*nativeShellConstant η
  let BX:=3*((cardI:ℝ)+(1+(cardI:ℝ))*(cardI:ℝ)*(K:ℝ)^2)
  let CX:=Real.sqrt BX*Real.exp ((η+1)*(S+K:ℝ))
  let KX:=CX*(3*(4*(step.L:ℝ)^4+1)*nativeShellConstant 1+3*(step.L:ℝ)^4*nativeShellConstant 1)
  let KR:=24*Real.exp η
  (1+KT+KT^2+KT^3)*KR+m*KT^3*KX

def rawTopNativeP2WeightCap432(step:ActualOrdinaryHistoryStep)(J:ℕ)(κmin:ℝ)(row:ActualOrdinaryRowConstants)(S:ℕ):ℝ:=
  let η:=actualOldHistUniformContourWidth432 J κmin row/4
  let BF:=4*Real.exp (2*η)*Real.sqrt (row.cdfine/(Fintype.card RawTopOrdinarySignedChannel432:ℝ))
  let BE:=4*Real.exp (2*η)*(Fintype.card HistTwo:ℝ)*actualOldUniformEllWeightedMass432 J κmin row*
    Real.sqrt (1/(Fintype.card RawTopOrdinarySignedChannel432:ℝ))
  let BN:=Real.exp (η*(S+step.L:ℝ))*(step.L+2:ℝ)*Real.sqrt (step.κ)
  (BF+BE+BN)*((3*(4*(step.L:ℝ)^4+1)+2*(Fintype.card HistTwo:ℝ)*(Fintype.card RawTopOrdinarySignedChannel432:ℝ)*3*(step.L:ℝ)^4+12)*nativeShellConstant (η/2))

def rawTopNativePhysicalQ0WeightedCap432(step:ActualOrdinaryHistoryStep)(J:ℕ)(κmin:ℝ)(row:ActualOrdinaryRowConstants)(S K cardI:ℕ):ℝ:=
  rawTopNativeP2WeightCap432 step J κmin row S*rawTopNativeP2WeightCap432 step J κmin row S+
    rawTopNativeL0WeightCap432 step S K cardI*rawTopNativeL0WeightCap432 step S K cardI

theorem rawTopNativeActualQ0Weighted432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)(ψ:Site M.val→A→(Fin 3→ℝ))
    (hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)
    (hMember:∀e:Link M.val,∀d:Fin step.J→(Fin 4→Fin step.L),member e (decode e d)=T.member d)
    (S:ℕ)(hSite:∀i:I,(canonicalRoute (T.lift i)).length≤S)
    (hParent:∀x:Site N.val,∃!i:I,(G).site (rawTopOriginalJointParent432 N M step x) i=x)
    (K:ℕ)(hLen:∀y i j o,((G).pairPath y i j o).length≤K)
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκmin:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (hcap:∀i j:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z i j|))
    (cut:RawTopOrdinaryCoordinate432 N)(hcd:0≤row.cdfine)(hκ:0≤step.κ):
    let ηL:=rawTopNativeL0WeightRate432 step
    let ηE:=actualOldHistUniformContourWidth432 J κmin row/8
    let σ:=min ηL ηE
    let a0:=rawTopNativeJointAnchor432 (N:=N) (M:=M) step.L
    let C:=rawTopNativePhysicalQ0WeightedCap432 step J κmin row S K (Fintype.card I)
    0<σ∧rawTopNativeRectCap432 a0 a0 σ (rawTopOriginalQ0432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut) C:=by
  classical
  letI : Nonempty HistTwo:=⟨⟨{0,1},by decide⟩⟩
  intro ηL ηE σ a0 C
  let center:RawTopOrdinaryCoordinate432 N:=fun _=>(((step.L-1)/2:ℕ):ZMod N.val)
  let r0:=rawTopNativeP2RowAnchor432 N M step.L cut center
  let g0:=rawTopNativeFineGaugeAnchor432 N M step.L
  let L0:=rawTopOriginalL0432 N M G rad step
  let C0:=rawTopNativeP2ReadMatrix432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut hcap
  let KL:=rawTopNativeL0WeightCap432 step S K (Fintype.card I)
  let KC:=rawTopNativeP2WeightCap432 step J κmin row S
  have hL:0<ηL∧rawTopNativeRectCap432 g0 a0 ηL L0 KL:=
    rawTopNativeActualL0Weighted432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad ψ hψ0 hψ he hδ hsmall
      K hLen S hSite hParent 1 (by norm_num)
  let q0:HistTwo:=Classical.choice inferInstance
  have hηE:0<ηE:=by
    have h:0<actualOldHistUniformContourWidth432 J κmin row/4:=
      (actualOldUniformEllWeightedCover432 J steps hA hJ κmin hmin hκmin row hRow q0 q0).1
    unfold ηE
    linarith
  have hσ:0<σ:=lt_min hL.1 hηE
  have hL0:rawTopNativeRectCap432 g0 a0 σ L0 KL:=
    rawTopNativeRectCapDowngrade432 g0 a0 ηL σ (min_le_left _ _) L0 KL hL.2
  have hC:rawTopNativeRectCap432 r0 a0 σ C0 KC:=
    rawTopNativeActualP2ReadWeighted432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ ψ hψ0 hψ he hδ hsmall hQpos
      hMember S hSite J steps hA hJ κmin hmin hκmin row hRow hcap cut σ hσ.le (min_le_right _ _)
  have hCt:=rawTopNativeRectCapTranspose432 r0 a0 σ C0 KC hC
  have hLt:=rawTopNativeRectCapTranspose432 g0 a0 σ L0 KL hL0
  have hCG:=rawTopNativeRectCapProduct432 a0 r0 a0 σ hσ.le C0ᵀ C0 KC KC hCt hC
  have hLG:=rawTopNativeRectCapProduct432 a0 g0 a0 σ hσ.le L0ᵀ L0 KL KL hLt hL0
  have hQ:rawTopOriginalNativeJointq432 N M G rad a b hδQ steps step row cut=C0ᵀ*C0:=
    rawTopNativeJointqGram432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ ψ hψ0 hψ he hδ hsmall hQpos
      steps row cut hcd hκ hcap
  refine ⟨hσ,?_⟩
  unfold rawTopOriginalQ0432
  rw [hQ]
  exact rawTopNativeRectCapAdd432 a0 a0 σ _ _ _ _ hCG hLG

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualQ0Weighted432
