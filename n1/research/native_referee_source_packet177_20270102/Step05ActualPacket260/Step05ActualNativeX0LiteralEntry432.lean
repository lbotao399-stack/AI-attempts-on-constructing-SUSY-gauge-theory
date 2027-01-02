import Step05ActualNativeX0FlatResponse432
import Step05ActualNativeCrossPeriodActualFrameResponse432

/-! Exact original X0 coordinate read from its genuine flat selected frame and normalized center response. -/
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
local instance x0LiteralDecEq:DecidableEq (RawTopOriginalJointTangent432 N M):=Classical.decEq _


theorem rawTopNativeX0LiteralEntry432(rad:ℝ)(ψ:Site M.val→A→(Fin 3→ℝ))
    (hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(K:ℕ)
    (hLen:∀y i j o,((G).pairPath y i j o).length≤K)
    (q:RawTopOriginalGaugeSite432 N)(j:RawTopOriginalJointTangent432 N M):
    let y:=rawTopOriginalJointParent432 N M step q.1
    let i:=rawTopOriginalJointMember432 N M G step q.1
    let p:Y:=Pi.single j 1
    let R:=rawTopNativeFlatFrameResponse432 (hNM:=hNM) T axialDecode member decode δF δQ Cn (fun ec=>p (.inl ec)) y
    rawTopOriginalX0432 N M G rad step q j=
      -p (.inr (y,q.2))-R i q.2+
        (Fintype.card (Fin step.J→(Fin 4→Fin step.L)):ℝ)⁻¹*∑d:Fin step.J→(Fin 4→Fin step.L),R (rawTopOriginalCenterSample432 G y d) q.2:=by
  classical
  intro y i p R
  have hX:=rawTopNativeX0FlatResponse432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad ψ hψ0 hψ he hδ hsmall K hLen p q
  have h:(rawTopOriginalX0432 N M G rad step*ᵥp) q=rawTopOriginalX0432 N M G rad step q j:=by
    simp [Matrix.mulVec,dotProduct,p,Pi.single_apply]
  rw [←h]
  exact hX

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeX0LiteralEntry432
