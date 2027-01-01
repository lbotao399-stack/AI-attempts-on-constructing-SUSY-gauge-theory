import Step05ActualNativeActualSelectedDQTwoStageReceiver432
import Step05ActualNativeMixedStageGermSlices432
import Step05ActualNativeMixedStageRightTrivialJet432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851
open scoped Matrix BigOperators Matrix.Norms.L2Operator ContDiff Topology
open Filter
set_option maxHeartbeats 2000000
noncomputable section
attribute [local instance] Classical.propDecidable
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
variable (U:Config N.val)(q:ActualOldDirectCol432 N)
local notation "b" => actualOldDirectFrameInput432 N q
local notation "Ut" => fun t:ℝ=>actualOldPhysicalInsertedField432 U (t • b)
local notation "Wt" => fun y:Site M.val=>actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift (T.order y)

local notation "Tsel" => actualOldNativeSameBorelSharedTable432 (hNM:=hNM) T U
local notation "A"=>ActualFrameInput N.val
variable {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E]
local notation "Y"=>E×ℝ

theorem rawTopNativeActualDirectFineBasisSupport432:
    ∀l:Link N.val,l≠q.1→∀c:Fin 3,b (l,c)=0:=by
  intro l hl c
  unfold actualOldDirectFrameInput432
  rw [if_neg]
  intro h
  exact hl (congrArg Prod.fst h)

/-! Same actual original independent fine strike, but only scalar inner
coordinate is varied while an external physical CLM P varies coarse
copied input. This preserves a genuine marked fine read even if its
external copied factor is identity. Norms use the sparse E×ℝ model,
not full fine-ambient derivative. -/
theorem rawTopNativeActualSelectedDQSparseReceiver432(a:Site M.val→TagA)(β:Link M.val→TagB)(hδQ:δQ≤1)(e:Link M.val)(c:Fin 3)
    (hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hmember:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=T.member d)
    (P:E→L[ℝ]A)
    (hGood:∀ᶠ u in 𝓝 (0:E),rawSiteOK432 G (actualOldPhysicalInsertedField432 U (P u)) e.1∧
      rawSiteOK432 G (actualOldPhysicalInsertedField432 U (P u)) (advance e.1 e.2)∧rawBondOK432 G (actualOldPhysicalInsertedField432 U (P u)) a e)
    (F:Y→Mat2)(hF:ContDiffAt ℝ 1 F 0)
    (hSame:(fun p:Y=>rawTopNativeActualTwoStageRawPredictor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U a β hδQ e (P p.1,p.2•b))=ᶠ[𝓝 0] F):
    (rawTopNativeActualSelectedDQExternal432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U q a β e c∘P)=ᶠ[𝓝 0]
      (fun u:E=>colorCoeff (rawTopNativeMixedStageRightTrivial432 F (1:ℝ) u) c):=by
  let f:=fun p:Y=>rawTopNativeActualTwoStageRawPredictor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U a β hδQ e (P p.1,p.2•b)
  have hSlice:=rawTopNativeMixedStageGermSlices432 f F (1:ℝ) hSame
  have hDiff:=rawTopNativeMixedStageExternalDifferentiable432 F hF
  filter_upwards [hGood,hSlice,hDiff] with u hu hs hd
  let V:=actualOldPhysicalInsertedField432 U (P u)
  simp only [Function.comp_apply]
  unfold rawTopNativeActualSelectedDQExternal432
  dsimp only
  rw [if_pos hu]
  have hRead:=actualOldNativeSameBorelSelectedDQValue432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    V q a β hδQ e c hδ hsmall hu.1 hu.2.1 hu.2.2 hmember
  have hSliceEq:(fun t:ℝ=>f (u,t•(1:ℝ)))=ᶠ[𝓝 (0:ℝ)] (fun t:ℝ=>F (u,t•(1:ℝ))):=hs.2
  have hD:deriv (fun t:ℝ=>f (u,t)) 0=fderiv ℝ F (u,0) (0,1):=by
    simpa using hSliceEq.deriv_eq.trans (rawTopNativeMixedStageFineLineDeriv432 F u (1:ℝ) hd)
  have hValue:fundamental (rawPredictor432 G V a β hδQ e)=F (u,0):=by
    have hh:=hs.1
    unfold f rawTopNativeActualTwoStageRawPredictor432 at hh
    simpa [actualOldPhysicalInsertedFieldZero432] using hh
  rw [←hRead]
  change colorCoeff (deriv (fun t:ℝ=>f (u,t)) 0*star (fundamental (rawPredictor432 G V a β hδQ e))) c=_
  rw [hD,hValue]
  rfl

theorem rawTopNativeActualSelectedDQSparseJet432(a:Site M.val→TagA)(β:Link M.val→TagB)(hδQ:δQ≤1)(e:Link M.val)(c:Fin 3)
    (hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hmember:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=T.member d)
    (P:E→L[ℝ]A)
    (hGood:∀ᶠ u in 𝓝 (0:E),rawSiteOK432 G (actualOldPhysicalInsertedField432 U (P u)) e.1∧
      rawSiteOK432 G (actualOldPhysicalInsertedField432 U (P u)) (advance e.1 e.2)∧rawBondOK432 G (actualOldPhysicalInsertedField432 U (P u)) a e)
    (F:Y→Mat2)(K:ℕ)(hF:ContDiffAt ℝ (K+1:ℕ∞ω) F 0)
    (hSame:(fun p:Y=>rawTopNativeActualTwoStageRawPredictor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U a β hδQ e (P p.1,p.2•b))=ᶠ[𝓝 0] F)
    (D:ℝ)(hD:1≤D)(hJet:∀j:ℕ,j≤K+1→‖iteratedFDeriv ℝ j F 0‖≤D^j):
    let f:=rawTopNativeActualSelectedDQExternal432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U q a β e c∘P
    ContDiffAt ℝ K f 0∧∀k:ℕ,k≤K→‖iteratedFDeriv ℝ k f 0‖≤‖rawTopColorCoeffCLM432 c‖*D*(2*D)^k:=by
  intro f
  have he:=rawTopNativeActualSelectedDQSparseReceiver432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U q a β hδQ e c
    hδ hsmall hmember P hGood F (hF.of_le (by simp)) hSame
  let L:=rawTopColorCoeffCLM432 c
  let W:=rawTopNativeMixedStageRightTrivial432 F (1:ℝ)
  have h:=rawTopNativeMixedStageRightTrivialJet432 F (1:ℝ) (by norm_num) K hF D hD hJet
  have he':f=ᶠ[𝓝 0] (L∘W):=he
  refine ⟨(L.contDiff.contDiffAt.comp _ h.1).congr_of_eventuallyEq he',?_⟩
  intro k hk
  rw [(he'.iteratedFDeriv (𝕜:=ℝ) k).self_of_nhds]
  exact (L.norm_iteratedFDeriv_comp_left h.1 (x:=0) (n:=k) (by exact_mod_cast hk)).trans
    ((mul_le_mul_of_nonneg_left (h.2 k hk) (norm_nonneg _)).trans_eq (by unfold L;ring))

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualSelectedDQSparseReceiver432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualSelectedDQSparseJet432
