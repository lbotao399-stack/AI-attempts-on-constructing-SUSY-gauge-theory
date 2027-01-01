import Step05ActualNativeActualP2ReadPointwise432
import Step05ActualNativeRectangularWeightedAdd432
import Step05ActualNativeJointCellShell432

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
local instance actualp2readweightedMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local instance : DecidableEq (RawTopOriginalJointTangent432 N M):=Classical.decEq _


theorem rawTopNativeActualP2ReadWeighted432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)(ψ:Site M.val→A→(Fin 3→ℝ))
    (hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)
    (hMember:∀e:Link M.val,∀d:Fin step.J→(Fin 4→Fin step.L),member e (decode e d)=T.member d)
    (S:ℕ)(hSite:∀i:I,(canonicalRoute (T.lift i)).length≤S)
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκmin:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (hcap:∀i j:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z i j|))
    (cut:RawTopOrdinaryCoordinate432 N)(σ:ℝ)(hσ:0≤σ)
    (hση:σ≤actualOldHistUniformContourWidth432 J κmin row/8):
    let center:RawTopOrdinaryCoordinate432 N:=fun _=>(((step.L-1)/2:ℕ):ZMod N.val)
    let η:=actualOldHistUniformContourWidth432 J κmin row/4
    let a0:=rawTopNativeP2RowAnchor432 N M step.L cut center
    let b0:=rawTopNativeJointAnchor432 (N:=N) (M:=M) step.L
    let C:=rawTopNativeP2ReadMatrix432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut hcap
    let BF:=4*Real.exp (2*η)*Real.sqrt (row.cdfine/(Fintype.card RawTopOrdinarySignedChannel432:ℝ))
    let BE:=4*Real.exp (2*η)*(Fintype.card HistTwo:ℝ)*actualOldUniformEllWeightedMass432 J κmin row*
      Real.sqrt (1/(Fintype.card RawTopOrdinarySignedChannel432:ℝ))
    let BN:=Real.exp (η*(S+step.L:ℝ))*(step.L+2:ℝ)*Real.sqrt (step.κ)
    let BK:=(BF+BE+BN)*((3*(4*(step.L:ℝ)^4+1)+2*(Fintype.card HistTwo:ℝ)*(Fintype.card RawTopOrdinarySignedChannel432:ℝ)*3*(step.L:ℝ)^4+12)*nativeShellConstant (η/2))
    rawTopNativeRectCap432 a0 b0 σ C BK:=by
  classical
  letI : Nonempty HistTwo:=⟨⟨{0,1},by decide⟩⟩
  intro center η a0 b0 C BF BE BN BK
  let q0:HistTwo:=Classical.choice inferInstance
  have hη:0<η:=(actualOldUniformEllWeightedCover432 J steps hA hJ κmin hmin hκmin row hRow q0 q0).1
  have hMass:0≤actualOldUniformEllWeightedMass432 J κmin row:=by
    have hpos:0≤∑'z:LiftVector,Real.exp (η*(actualOrdinaryEllCoverLength432 z:ℝ))*|actualOldLiteralEllCoeff432 steps row z q0 q0|:=
      tsum_nonneg (fun _=>by positivity)
    exact hpos.trans (actualOldUniformEllWeightedCover432 J steps hA hJ κmin hmin hκmin row hRow q0 q0).2.2
  have hB:0≤BF+BE+BN:=by unfold BF BE BN;positivity
  have hS:0≤nativeShellConstant (η/2):=tsum_nonneg (fun _=>by positivity)
  have hBK:0≤BK:=by unfold BK;positivity
  have hp(k:RawTopNativeJointRow432 N M)(p:RawTopOriginalJointTangent432 N M):
      rawTopNativeRectWeight432 a0 b0 σ C k p≤(BF+BE+BN)*Real.exp (-(η/2)*dist (a0 k) (b0 p)):=by
    let d:=dist (a0 k) (b0 p)
    have hd:0≤d:=dist_nonneg
    have hh:=rawTopNativeActualP2ReadPointwise432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ ψ hψ0 hψ he hδ hsmall hQpos hMember S hSite
      J steps hA hJ κmin hmin hκmin row hRow hcap cut k p
    change Real.exp (η*d)*|C k p|≤BF+BE+BN at hh
    have he:σ*d≤η*d+(-(η/2)*d):=by
      change σ≤(actualOldHistUniformContourWidth432 J κmin row)/8 at hση
      have h1:σ≤η/2:=by unfold η;linarith
      nlinarith [mul_le_mul_of_nonneg_right h1 hd]
    unfold rawTopNativeRectWeight432
    change Real.exp (σ*d)*|C k p|≤_
    calc
      _≤Real.exp (η*d+(-(η/2)*d))*|C k p|:=mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) (abs_nonneg _)
      _=(Real.exp (η*d)*|C k p|)*Real.exp (-(η/2)*d):=by rw [Real.exp_add];ring
      _≤_:=(mul_le_mul_of_nonneg_right hh (Real.exp_nonneg _))
  refine ⟨hBK,?_,?_⟩
  · intro k
    refine (Finset.sum_le_sum (fun p _=>hp k p)).trans ?_
    rw [←Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (rawTopNativeJointCellShell432 (hNM:=hNM) (η/2) (by linarith) (a0 k)) hB).trans ?_
    unfold BK
    apply mul_le_mul_of_nonneg_left _ hB
    nlinarith [show 0≤(2*(Fintype.card HistTwo:ℝ)*(Fintype.card RawTopOrdinarySignedChannel432:ℝ)*3*(step.L:ℝ)^4+12)*nativeShellConstant (η/2) by positivity]
  · intro p
    refine (Finset.sum_le_sum (fun k _=>hp k p)).trans ?_
    rw [←Finset.mul_sum]
    simp_rw [dist_comm _ (b0 p)]
    refine (mul_le_mul_of_nonneg_left (rawTopNativeP2RowShell432 N M step.L step.hL hNM cut center (η/2) (by linarith) (b0 p)) hB).trans ?_
    unfold BK
    apply mul_le_mul_of_nonneg_left _ hB
    nlinarith [show 0≤3*(4*(step.L:ℝ)^4+1)*nativeShellConstant (η/2) by positivity]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualP2ReadWeighted432
