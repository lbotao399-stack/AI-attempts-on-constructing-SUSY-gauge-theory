import Step05ActualNativeJointP2Unified432
import Step05ActualNativeJointNoiseFullQuadratic432
import Step05ActualNativeJointBondActualLine432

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

def rawTopNativeActualLineAverage432(p:Y)(e:Link M.val)(c:Fin 3):ℝ:=
  (Fintype.card (Fin step.J→(Fin 4→Fin step.L)):ℝ)⁻¹*
  ∑d:Fin step.J→(Fin 4→Fin step.L),sumSigned (fun l=>p (.inl (l,c))) ((G).site e.1 (T.member d)) (List.replicate step.L (.inl e.2))

theorem rawTopNativeJointP2FullPhysical432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (ψ:Site M.val→A→(Fin 3→ℝ))(hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)
    (hMember:∀e:Link M.val,∀d:Fin step.J→(Fin 4→Fin step.L),member e (decode e d)=T.member d)
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)
    (p:Y)(B:RawTopPhysicalPotential432 M.val):
    rawTopOriginalNativeJointP2_432 N M G rad a b hδQ steps step row cut p B=
      rawTopOrdinaryFineP2_432 N steps row cut (fun _=>(((step.L-1)/2:ℕ):ZMod N.val)) (rawTopOriginalJointFine432 N M p)+
      (step.κ/2)*∑e:Link M.val,∑c:Fin 3,
        (B e c-(p (.inr (e.1,c))-p (.inr (advance e.1 e.2,c))+
          rawTopNativeActualLineAverage432 (hNM:=hNM) T axialDecode member decode δF δQ Cn p e c))^2:=by
  have heq:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a):=
    he.mono fun a ha y=>(ha y).1
  unfold rawTopOriginalNativeJointP2_432
  dsimp only
  rw [rawTopNativeJointNoiseFullQuadratic432 (hNM:=hNM) T axialDecode member decode δF δQ Cn step.κ rad ψ hψ0 hψ he hδ hsmall hQpos a b hδQ p B]
  simp_rw [rawTopNativeJointBondLinearRadial432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ ψ hψ heq hδ hsmall hQpos]
  simp_rw [rawTopNativeJointBondActualLine432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ ψ hψ0 hψ he hδ hsmall hQpos hMember]
  rfl

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointP2FullPhysical432
