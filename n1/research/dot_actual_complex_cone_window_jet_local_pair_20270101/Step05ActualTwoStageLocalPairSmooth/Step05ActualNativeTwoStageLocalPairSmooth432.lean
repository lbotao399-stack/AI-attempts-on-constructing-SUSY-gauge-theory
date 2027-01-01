import Step05ActualNativeTwoStageLocalPairModel432
import Step05ActualNativeWeakRootedModelCompactOrder432
import Step05ActualNativeTwoStageWeakGerm432
import Step05ActualNativeUniformIBorelLocalBranch432
import Step05ActualNativeActualSelectedDQTwoStageReceiver432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851
open XuGap.ActualPredictorTrueMean851 XuGap.ActualNativeQuaternionChord851
open scoped Matrix BigOperators Matrix.Norms.L2Operator ContDiff Topology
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
local notation "A" => ActualFrameInput N.val
local notation "Ut" => actualOldPhysicalInsertedField432 U

local notation "Y"=>A×A
local notation "Bank"=>ActualOldBasedMatrixBank432 I
local notation "Z"=>FrameVec I

/-! True local selected model smoothness at independently selected
physical endpoint branches. No quantitative fixed-I compact radius
is needed, only genuine local IFT germ at the actual bank. -/
theorem rawTopNativeTwoStageLocalModelRootedSmooth432(ψ:Bank→Z)(U0:Config N.val)(y:Site M.val)(i:I)(K:ℕ)
    (hψ:ContDiffAt ℝ K ψ (actualOldNativePhysicalBasedBank432 (hNM:=hNM) T y U0)):
    ContDiffAt ℝ K (rawTopNativeTwoStageModelRooted432 (hNM:=hNM) T ψ U0 y i) 0:=by
  let B:=rawTopNativeTwoStageActualBasedBank432 U0 (fineCenter step.L step.hL hNM y) T.lift (T.order y)
  have he:B 0=actualOldNativePhysicalBasedBank432 (hNM:=hNM) T y U0:=by
    -- Direct bank read, without applying any unknown branch.
    funext i j o x y
    unfold B rawTopNativeTwoStageActualBasedBank432 actualOldNativePhysicalBasedBank432
    simp only [Prod.fst_zero,Prod.snd_zero,actualOldPhysicalInsertedFieldZero432]
  have hB:ContDiffAt ℝ K B 0:=(rawTopNativeTwoStageActualBasedBankSmooth432 U0 (fineCenter step.L step.hL hNM y) T.lift (T.order y)).contDiffAt.of_le (by simp)
  have hZ:ContDiffAt ℝ K (ψ∘B) 0:=by rw [←he] at hψ;exact hψ.comp 0 hB
  have hR(j:I)(s:Bool):ContDiffAt ℝ K (rawTopNativeFixedColorFactor432 s∘rawTopNativeWeakFrameMemberRead432 j∘ψ∘B) 0:=by
    have h1:ContDiffAt ℝ K (rawTopNativeWeakFrameMemberRead432 j∘ψ∘B) (0:Y):=
      (rawTopNativeWeakFrameMemberRead432 j).contDiff.contDiffAt.comp (0:Y) hZ
    exact ((rawTopNativeFixedColorFactorSmooth432 s).contDiffAt.of_le (by simp)).comp (0:Y) h1
  have hW:ContDiffAt ℝ K (rawTopNativeTwoStageWordMatrix432 U0 (rawTopNativePathDescriptors432
    (fineCenter step.L step.hL hNM y) (actualOrderedLiftRoute (T.order y) (T.lift i)))) 0:=
    (rawTopNativeTwoStageWordSmooth432 U0 _).contDiffAt.of_le (by simp)
  exact ((hR T.r0 false).mul (hR i true)).mul hW

theorem rawTopNativeTwoStageLocalPairMeanSmooth432(ψL ψR:Bank→Z)(U0:Config N.val)(e:Link M.val)(K:ℕ)
    (hψL:ContDiffAt ℝ K ψL (actualOldNativePhysicalBasedBank432 (hNM:=hNM) T e.1 U0))
    (hψR:ContDiffAt ℝ K ψR (actualOldNativePhysicalBasedBank432 (hNM:=hNM) T (advance e.1 e.2) U0)):
    ContDiffAt ℝ K (rawTopNativeTwoStageLocalPairMean432 (hNM:=hNM) T axialDecode member decode δF δQ Cn ψL ψR U0 e) 0:=by
  unfold rawTopNativeTwoStageLocalPairMean432
  apply ContDiffAt.sum
  intro d _
  have hL:=rawTopNativeTwoStageLocalModelRootedSmooth432 (hNM:=hNM) T ψL U0 e.1 ((G).sampleLeft e d) K hψL
  have hR:=rawTopNativeTwoStageLocalModelRootedSmooth432 (hNM:=hNM) T ψR U0 (advance e.1 e.2) ((G).sampleRight e d) K hψR
  have hW:ContDiffAt ℝ K (rawTopNativeTwoStageWordMatrix432 U0 (rawTopNativePathDescriptors432
    ((G).site e.1 ((G).sampleLeft e d)) (List.replicate (G).L (.inl e.2)))) 0:=
    (rawTopNativeTwoStageWordSmooth432 U0 _).contDiffAt.of_le (by simp)
  have hAdj:=rawTopNativeMat2StarCLM432.contDiff.contDiffAt.comp 0 hR
  have h:=((hL.mul hW).mul hAdj)
  change ContDiffAt ℝ K (fun p:Y=>(rawBondWeight432 G e d:ℂ) • rawTopNativeTwoStageLocalPairConnector432 (hNM:=hNM) T axialDecode member decode δF δQ Cn ψL ψR U0 e d p) 0
  have he:(fun p:Y=>(rawBondWeight432 G e d:ℂ) • rawTopNativeTwoStageLocalPairConnector432 (hNM:=hNM) T axialDecode member decode δF δQ Cn ψL ψR U0 e d p)=
    ((fun _ :Y=>rawBondWeight432 G e d) • rawTopNativeTwoStageLocalPairConnector432 (hNM:=hNM) T axialDecode member decode δF δQ Cn ψL ψR U0 e d):=by funext p;simp
  rw [he]
  exact contDiffAt_const.smul h

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeTwoStageLocalModelRootedSmooth432
#print axioms Step17Source.Occupied.Marked.rawTopNativeTwoStageLocalPairMeanSmooth432
