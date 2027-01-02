import Step05ActualNativeSignedPhysicalPolynomial432
import Step05ActualNativeActualPhysicalRootedTensors432

/-! Every genuine original P3/P4 value equals the complete numbered
rooted local polynomial on the same original physical strike.
No aggregation over period-sized Unit roots or chosen new coefficients. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851 XuGap.ActualPredictorTrueMean851 XuGap.ActualNativeQuaternionChord851
open scoped Matrix BigOperators Matrix.Norms.L2Operator ContDiff Topology
open Filter
set_option maxHeartbeats 1200000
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

local notation "X" => RawTopActualJointAllInput432 N M
local notation "Y"=>RawTopOriginalJointTangent432 N M→ℝ



local notation "H"=>RawTopOrdinarySignedChannel432
local notation "R"=>H×Site N.val
local notation "W"=>RawTopNativeJointAllSlot432 N M
local instance :DecidableEq W:=Classical.decEq _
local notation "cent"=>(fun (_:Fin 4)=>(((step.L-1)/2:ℕ):ZMod N.val))

theorem rawTopNativeActualPhysicalRootedCubicPolynomial432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)(cut:RawTopOrdinaryCoordinate432 N)
    (old3:RawTopDirectC3Bank432)(u:ℝ)(hu:0<u)(hOld3:rawTopActualC3PriorWeighted432 old3 u)
    (v:Y)(B:RawTopPhysicalPotential432 M.val)
    (hs:∀e:Link M.val,ContDiffAt ℝ 3 (rawTopNativeFixedJointNoiseTrace432∘rawTopNativeActualNoiseBondFactors432
      (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e) 0):
    rawTopOriginalNativeJointP3_432 N M G rad a b hδQ steps step row cut old3 v B=
      rawTopNativeTensorPolynomial432
        (rawTopNativeActualPhysicalRootedCubicTensor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut old3)
        (rawTopNativeJointAllRead432 N M (rawTopNativeOriginalAllStrike432 (N:=N) (M:=M) v B)):=by
  let A0:=rawTopOriginalJointFine432 N M v
  let p:=rawTopNativeOriginalAllStrike432 (N:=N) (M:=M) v B
  let z:=rawTopNativeJointAllRead432 N M p
  let T1:=rawTopNativeSignedAverageRootTensor432 N (rawTopNativeFineP3RootTensor432 steps row) cut cent
  let T2:=rawTopNativeSignedAverageRootTensor432 N (rawTopNativeActualC3PriorLeadingTensor432 (N:=N) old3) cut 0
  let U1:=rawTopNativeTensorZeroExtend432 (rawTopNativeFineJointTensorEmbed432 N M) T1
  let U2:=rawTopNativeTensorZeroExtend432 (rawTopNativeFineJointTensorEmbed432 N M) T2
  let U3:=fun e q=>(step.κ/2)*rawTopNativeActualNoiseBondTensor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e 3 q
  have h1:rawTopOrdinaryFineP3_432 N steps row cut cent A0=rawTopNativeTensorPolynomial432 U1 z:=
    (rawTopNativeSignedFineP3Polynomial432 N J steps hA hJ κmin hmin hκ row hRow cut cent A0).trans
      (rawTopNativeFineJointTensorRead432 N M T1 p).symm
  have h2:rawTopDirectC3Leading432 N cut 0 old3 A0=rawTopNativeTensorPolynomial432 U2 z:=
    (rawTopNativeSignedPriorC3LeadingPolynomial432 N u hu old3 hOld3 cut 0 A0).trans
      (rawTopNativeFineJointTensorRead432 N M T2 p).symm
  have h3:rawTopOriginalJointNoiseCoeff432 G step.κ rad a b hδQ A0 (rawTopOriginalJointFrame432 N M v) B 3=
      rawTopNativeTensorPolynomial432 U3 z:=
    rawTopNativeActualNoiseCoeffPolynomial432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ 3 v B hs
  have hR:rawTopNativeTensorPolynomial432 (rawTopNativeTensorRootSum432 (rawTopNativeTensorRootSum432 U1 U2) U3) z=
      (rawTopNativeTensorPolynomial432 U1 z+rawTopNativeTensorPolynomial432 U2 z)+rawTopNativeTensorPolynomial432 U3 z:=
    (rawTopNativeTensorRootSumPolynomial432 _ U3 z).trans
      (congrArg (fun a:ℝ=>a+rawTopNativeTensorPolynomial432 U3 z) (rawTopNativeTensorRootSumPolynomial432 U1 U2 z))
  change _=rawTopNativeTensorPolynomial432 (rawTopNativeTensorRootSum432 (rawTopNativeTensorRootSum432 U1 U2) U3) z
  rw [hR,←h1,←h2,←h3]
  change rawTopOrdinaryFineP3_432 N steps row cut cent A0+
    rawTopOriginalJointNoiseCoeff432 G step.κ rad a b hδQ A0 (rawTopOriginalJointFrame432 N M v) B 3+
      rawTopDirectC3Leading432 N cut 0 old3 A0=_
  ac_rfl

theorem rawTopNativeActualPhysicalRootedQuarticPolynomial432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)(cut:RawTopOrdinaryCoordinate432 N)
    (old3:RawTopDirectC3Bank432)(old4:RawTopDirectC4Bank432)(u:ℝ)(hu:0<u)
    (hOld3:rawTopActualC3PriorWeighted432 old3 u)(hOld4:rawTopActualC4PriorWeighted432 old4 u)
    (v:Y)(B:RawTopPhysicalPotential432 M.val)
    (hs:∀e:Link M.val,ContDiffAt ℝ 4 (rawTopNativeFixedJointNoiseTrace432∘rawTopNativeActualNoiseBondFactors432
      (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e) 0):
    rawTopOriginalNativeJointP4_432 N M G rad a b hδQ steps step row cut old3 old4 v B=
      rawTopNativeTensorPolynomial432
        (rawTopNativeActualPhysicalRootedQuarticTensor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut old3 old4)
        (rawTopNativeJointAllRead432 N M (rawTopNativeOriginalAllStrike432 (N:=N) (M:=M) v B)):=by
  let A0:=rawTopOriginalJointFine432 N M v
  let p:=rawTopNativeOriginalAllStrike432 (N:=N) (M:=M) v B
  let z:=rawTopNativeJointAllRead432 N M p
  let T1:=rawTopNativeSignedAverageRootTensor432 N (rawTopNativeFineP4RootTensor432 steps row) cut cent
  let T2:=rawTopNativeSignedAverageRootTensor432 N (rawTopNativeActualC3PriorQuarticTensor432 (N:=N) old3) cut 0
  let T3:=rawTopNativeSignedAverageRootTensor432 N (rawTopNativeActualC4PriorLeadingTensor432 (N:=N) old4) cut 0
  let U1:=rawTopNativeTensorZeroExtend432 (rawTopNativeFineJointTensorEmbed432 N M) T1
  let U2:=rawTopNativeTensorZeroExtend432 (rawTopNativeFineJointTensorEmbed432 N M) T2
  let U3:=rawTopNativeTensorZeroExtend432 (rawTopNativeFineJointTensorEmbed432 N M) T3
  let U4:=fun e q=>(step.κ/2)*rawTopNativeActualNoiseBondTensor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e 4 q
  have h1:rawTopOrdinaryFineP4_432 N steps row cut cent A0=rawTopNativeTensorPolynomial432 U1 z:=
    (rawTopNativeSignedFineP4Polynomial432 N J steps hA hJ κmin hmin hκ row hRow cut cent A0).trans
      (rawTopNativeFineJointTensorRead432 N M T1 p).symm
  have h2:rawTopDirectC3Quartic432 N cut 0 old3 A0=rawTopNativeTensorPolynomial432 U2 z:=
    (rawTopNativeSignedPriorC3QuarticPolynomial432 N u hu old3 hOld3 cut 0 A0).trans
      (rawTopNativeFineJointTensorRead432 N M T2 p).symm
  have h3:rawTopDirectC4Leading432 N cut 0 old4 A0=rawTopNativeTensorPolynomial432 U3 z:=
    (rawTopNativeSignedPriorC4LeadingPolynomial432 N u hu old4 hOld4 cut 0 A0).trans
      (rawTopNativeFineJointTensorRead432 N M T3 p).symm
  have h4:rawTopOriginalJointNoiseCoeff432 G step.κ rad a b hδQ A0 (rawTopOriginalJointFrame432 N M v) B 4=
      rawTopNativeTensorPolynomial432 U4 z:=
    rawTopNativeActualNoiseCoeffPolynomial432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ 4 v B hs
  have hR:rawTopNativeTensorPolynomial432 (rawTopNativeTensorRootSum432
      (rawTopNativeTensorRootSum432 U1 (rawTopNativeTensorRootSum432 U2 U3)) U4) z=
      (rawTopNativeTensorPolynomial432 U1 z+(rawTopNativeTensorPolynomial432 U2 z+rawTopNativeTensorPolynomial432 U3 z))+
        rawTopNativeTensorPolynomial432 U4 z:=by
    rw [rawTopNativeTensorRootSumPolynomial432,rawTopNativeTensorRootSumPolynomial432,rawTopNativeTensorRootSumPolynomial432]
  change _=rawTopNativeTensorPolynomial432 (rawTopNativeTensorRootSum432
    (rawTopNativeTensorRootSum432 U1 (rawTopNativeTensorRootSum432 U2 U3)) U4) z
  rw [hR,←h1,←h2,←h3,←h4]
  change rawTopOrdinaryFineP4_432 N steps row cut cent A0+
    rawTopOriginalJointNoiseCoeff432 G step.κ rad a b hδQ A0 (rawTopOriginalJointFrame432 N M v) B 4+
      rawTopDirectC3Quartic432 N cut 0 old3 A0+rawTopDirectC4Leading432 N cut 0 old4 A0=_
  ac_rfl

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualPhysicalRootedCubicPolynomial432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualPhysicalRootedQuarticPolynomial432
