import Step05ActualNativeSignedLinearBasisLiftRead432
import Step05ActualNativeLinearPolarRow432
import Step05ActualNativeP2FineRowAsLinear432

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
local instance actualp2localfentryMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local instance : DecidableEq (RawTopOriginalJointTangent432 N M):=Classical.decEq _


theorem rawTopNativeActualP2FrameFineRowZero432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)
    (hcap:∀i j:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z i j|))
    (h:RawTopOrdinarySignedChannel432)(e:RawTopNativeFineFaceColor432 N)(role:Bool)(p:Site M.val×Fin 3):
    rawTopNativeP2ReadMatrix432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
        steps row cut hcap (.inl (h,e,role)) (.inr p)=0:=by
  classical
  cases role
  · rw [rawTopNativeActualP2FineFRowAsLinear432]
    rw [rawTopNativeJointFineBasisInr432]
    change _ * (rawTopNativeFineLinearF432 N e) ((rawTopNativeSignedLinear432 N cut _ h) 0)=0
    rw [map_zero,map_zero,mul_zero]
  · rw [rawTopNativeActualP2FineERowAsLinear432]
    rw [rawTopNativeJointFineBasisInr432]
    change _ * (rawTopNativeFineLinearE432 N steps row e (hcap e.2.1)) ((rawTopNativeSignedLinear432 N cut _ h) 0)=0
    rw [map_zero,map_zero,mul_zero]

theorem rawTopNativeActualP2FineFRowLiftedRead432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:LiftVector)
    (hcap:∀i j:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z i j|))
    (h:RawTopOrdinarySignedChannel432)(e:RawTopNativeFineFaceColor432 N)(q:RawTopNativeLiftedJetSlot432):
    let center:LiftVector:=fun _=>(((step.L-1)/2:ℕ):ℤ)
    let v:=rawTopNativeSignedLiftInverseSlot432 cut center h q
    let σ:ℝ:=if h.2 v.1.2 then 1 else -1
    rawTopNativeP2ReadMatrix432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
        steps row (fun j=>(cut j:ZMod N.val)) hcap (.inl (h,e,false)) (.inl (rawTopNativePeriodizeLiftJet432 q))=
      Real.sqrt (row.cdfine/(Fintype.card RawTopOrdinarySignedChannel432:ℝ))*
      (σ*rawTopNativeFineFRowTensor432 1 e.2.1 e.2.2 e.1 (fun _=>rawTopNativePeriodizeLiftJet432 v)):=by
  classical
  intro center v σ
  rw [rawTopNativeActualP2FineFRowAsLinear432,rawTopNativeJointFineBasisInl432]
  have hS:=rawTopNativeSignedBasisLiftRead432 (N:=N) cut center h q
  dsimp only at hS
  have hc:(fun j:Fin 4=>(center j:ZMod N.val))=(fun _:Fin 4=>(((step.L-1)/2:ℕ):ZMod N.val)):=by
    funext j
    have hdiv:(((step.L-1:ℕ):ℤ)/2:ℤ)=(((step.L-1)/2:ℕ):ℤ):=(Int.natCast_ediv _ _).symm
    change ((((step.L-1:ℕ):ℤ)/2:ℤ):ZMod N.val)=_
    simpa only [Int.cast_natCast] using congrArg (fun z:ℤ=>(z:ZMod N.val)) hdiv
  rw [hc] at hS
  rw [hS,map_smul,smul_eq_mul]
  have hL:=rawTopNativeFineFRowOneRead432 (N:=N) e.2.1 e.2.2 e.1 (rawTopNativePeriodizeLiftJet432 v)
  rw [←hL]

theorem rawTopNativeActualP2FineERowLiftedRead432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)(cut:LiftVector)
    (hcap:∀i j:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z i j|))
    (h:RawTopOrdinarySignedChannel432)(e:RawTopNativeFineFaceColor432 N)(q:RawTopNativeLiftedJetSlot432):
    let center:LiftVector:=fun _=>(((step.L-1)/2:ℕ):ℤ)
    let v:=rawTopNativeSignedLiftInverseSlot432 cut center h q
    let σ:ℝ:=if h.2 v.1.2 then 1 else -1
    rawTopNativeP2ReadMatrix432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
        steps row (fun j=>(cut j:ZMod N.val)) hcap (.inl (h,e,true)) (.inl (rawTopNativePeriodizeLiftJet432 q))=
      Real.sqrt (1/(Fintype.card RawTopOrdinarySignedChannel432:ℝ))*
      (σ*rawTopNativeFineERowTensor432 1 steps row e.2.1 e.2.2 e.1 (fun _=>rawTopNativePeriodizeLiftJet432 v)):=by
  classical
  intro center v σ
  rw [rawTopNativeActualP2FineERowAsLinear432,rawTopNativeJointFineBasisInl432]
  have hS:=rawTopNativeSignedBasisLiftRead432 (N:=N) cut center h q
  dsimp only at hS
  have hc:(fun j:Fin 4=>(center j:ZMod N.val))=(fun _:Fin 4=>(((step.L-1)/2:ℕ):ZMod N.val)):=by
    funext j
    have hdiv:(((step.L-1:ℕ):ℤ)/2:ℤ)=(((step.L-1)/2:ℕ):ℤ):=(Int.natCast_ediv _ _).symm
    change ((((step.L-1:ℕ):ℤ)/2:ℤ):ZMod N.val)=_
    simpa only [Int.cast_natCast] using congrArg (fun z:ℤ=>(z:ZMod N.val)) hdiv
  rw [hc] at hS
  rw [hS,map_smul,smul_eq_mul]
  have hL:=rawTopNativeFineERowOneRead432 (N:=N) J steps hA hJ κmin hmin hκ row hRow e.2.1 e.2.2 e.1
    (rawTopNativePeriodizeLiftJet432 v) (hcap e.2.1)
  rw [←hL]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualP2FrameFineRowZero432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualP2FineFRowLiftedRead432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualP2FineERowLiftedRead432
