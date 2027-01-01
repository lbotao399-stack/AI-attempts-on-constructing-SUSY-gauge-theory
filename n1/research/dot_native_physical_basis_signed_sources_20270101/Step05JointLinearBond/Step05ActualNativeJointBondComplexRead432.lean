import Step05ActualNativeJointBondActualLine432
import Step05ActualNativeCenteredBondDerivative432
import Step05ActualNativeJointBondLinear432
import Step05ActualNativeClosedCochain432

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

def rawTopNativeJointComplexBond432
    (step:ActualOrdinaryHistoryStep){hNM:N.val=step.L*M.val}
    (Af:Link N.val→Fin 3→ℂ)(χ:Site M.val→Fin 3→ℂ)(e:Link M.val)(c:Fin 3):ℂ:=
  χ e.1 c-χ (advance e.1 e.2) c+
    actualOldNativeStraightLinear432 step hNM (fun x i=>Af (x,i.1) i.2) e.1 e.2 c

theorem rawTopNativeJointBondComplexRead432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (ψ:Site M.val→A→(Fin 3→ℝ))(hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)
    (hMember:∀e:Link M.val,∀d:Fin step.J→(Fin 4→Fin step.L),member e (decode e d)=T.member d)
    (p:Y)
    (e:Link M.val)(c:Fin 3):
    (rawTopNativeJointBondLinear432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e c p:ℂ)=
      rawTopNativeJointComplexBond432 (hNM:=hNM) step
        (fun e c=>(p (.inl (e,c)):ℂ)) (fun y c=>(p (.inr (y,c)):ℂ)) e c:=by
  rw [rawTopNativeJointBondActualLine432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
    ψ hψ0 hψ he hδ hsmall hQpos hMember]
  push_cast
  unfold rawTopNativeJointComplexBond432 actualOldNativeStraightLinear432
  have hCard:(Fintype.card (Fin step.J→Fin 4→Fin step.L):ℂ)=
      (step.L:ℂ)^(4*step.J):=by simp [Fintype.card_fun,←pow_mul]
  have hs(d:Fin step.J→Fin 4→Fin step.L):
    (sumSigned (fun l=>p (.inl (l,c))) ((G).site e.1 (T.member d))
      (List.replicate step.L (.inl e.2)):ℂ)=
      ∑j:Fin step.L,(p (.inl ((endSigned (fineCenter step.L step.hL hNM e.1)
        (canonicalRoute (actualA0NativeOrderedDrawOffset432 step.L step.J d+Pi.single e.2 (j.val:ℤ))),e.2),c)):ℂ):=by
    rw [actualOldNativeReplicatePositiveSum432]
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    change (p (.inl ((endSigned (endSigned (fineCenter step.L step.hL hNM e.1)
      (canonicalRoute (T.lift (T.member d)))) (List.replicate j.val (.inl e.2)),e.2),c)):ℂ)=_
    rw [T.memberLift,actualOldNativeReplicateAfterOffset432]
    rfl
  simp_rw [hs,hCard,one_div]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointBondComplexRead432
