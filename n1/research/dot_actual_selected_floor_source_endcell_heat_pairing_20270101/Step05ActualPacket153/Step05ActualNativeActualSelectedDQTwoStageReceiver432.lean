import ActualOldNativeSameBorelPhysicalDQValue432
import Step05ActualNativeTwoStageGermSlices432
import Step05ActualNativeTwoStageRightTrivialJet432
import Step05ActualNativePhysicalJetUniformPrice432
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
local notation "Y"=>A×A

def rawTopNativeActualSelectedDQExternal432(a:Site M.val→TagA)(β:Link M.val→TagB)(e:Link M.val)(c:Fin 3)(u:A):ℝ:=
  let V:=actualOldPhysicalInsertedField432 U u
  if rawSiteOK432 G V e.1∧rawSiteOK432 G V (advance e.1 e.2)∧rawBondOK432 G V a e then
    actualOldDirectReferenceDQValue432 N V
      (actualFirstSharedSiteBondRecord432 N M step.L step.J (actualOldNativeSameBorelSharedTable432 (hNM:=hNM) T V) step.hL hNM e) c q
  else 0

def rawTopNativeActualTwoStageRawPredictor432(a:Site M.val→TagA)(β:Link M.val→TagB)(hδQ:δQ≤1)(e:Link M.val)(p:Y):Mat2:=
  fundamental (rawPredictor432 G (actualOldPhysicalInsertedField432 (actualOldPhysicalInsertedField432 U p.1) p.2) a β hδQ e)

theorem rawTopNativeActualSelectedDQTwoStageReceiver432(a:Site M.val→TagA)(β:Link M.val→TagB)(hδQ:δQ≤1)(e:Link M.val)(c:Fin 3)
    (hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hmember:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=T.member d)
    (hGood:∀ᶠ u in 𝓝 (0:A),rawSiteOK432 G (actualOldPhysicalInsertedField432 U u) e.1∧
      rawSiteOK432 G (actualOldPhysicalInsertedField432 U u) (advance e.1 e.2)∧rawBondOK432 G (actualOldPhysicalInsertedField432 U u) a e)
    (F:Y→Mat2)(hF:ContDiffAt ℝ 1 F 0)
    (hSame:rawTopNativeActualTwoStageRawPredictor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U a β hδQ e=ᶠ[𝓝 0] F):
    rawTopNativeActualSelectedDQExternal432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U q a β e c=ᶠ[𝓝 0]
      (fun u:A=>colorCoeff (rawTopNativeTwoStageRightTrivial432 F b u) c):=by
  let f:=rawTopNativeActualTwoStageRawPredictor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U a β hδQ e
  have hSlice:=rawTopNativeTwoStageGermSlices432 f F b hSame
  have hDiff:=rawTopNativeTwoStageExternalDifferentiable432 F hF
  filter_upwards [hGood,hSlice,hDiff] with u hu hs hd
  let V:=actualOldPhysicalInsertedField432 U u
  unfold rawTopNativeActualSelectedDQExternal432
  dsimp only
  rw [if_pos hu]
  have hRead:=actualOldNativeSameBorelSelectedDQValue432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    V q a β hδQ e c hδ hsmall hu.1 hu.2.1 hu.2.2 hmember
  have hSliceEq:(fun t:ℝ=>f (u,t•b))=ᶠ[𝓝 (0:ℝ)] (fun t:ℝ=>F (u,t•b)):=hs.2
  have hD:deriv (fun t:ℝ=>f (u,t•b)) 0=fderiv ℝ F (u,0) (0,b):=
    hSliceEq.deriv_eq.trans (rawTopNativeTwoStageFineLineDeriv432 F u b hd)
  have hValue:fundamental (rawPredictor432 G V a β hδQ e)=F (u,0):=by
    have hh:=hs.1
    unfold f rawTopNativeActualTwoStageRawPredictor432 at hh
    rw [actualOldPhysicalInsertedFieldZero432] at hh
    exact hh
  rw [←hRead]
  change colorCoeff (deriv (fun t:ℝ=>f (u,t•b)) 0*star (fundamental (rawPredictor432 G V a β hδQ e))) c=_
  rw [hD,hValue]
  rfl

theorem rawTopNativeActualDirectFineBasisNorm432:‖b‖≤1:=by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1)).2
  intro i
  unfold actualOldDirectFrameInput432
  split <;>norm_num

theorem rawTopNativeActualSelectedDQTwoStageJet432(a:Site M.val→TagA)(β:Link M.val→TagB)(hδQ:δQ≤1)(e:Link M.val)(c:Fin 3)
    (hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hmember:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=T.member d)
    (hGood:∀ᶠ u in 𝓝 (0:A),rawSiteOK432 G (actualOldPhysicalInsertedField432 U u) e.1∧
      rawSiteOK432 G (actualOldPhysicalInsertedField432 U u) (advance e.1 e.2)∧rawBondOK432 G (actualOldPhysicalInsertedField432 U u) a e)
    (F:Y→Mat2)(K:ℕ)(hF:ContDiffAt ℝ (K+1:ℕ∞ω) F 0)
    (hSame:rawTopNativeActualTwoStageRawPredictor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U a β hδQ e=ᶠ[𝓝 0] F)
    (D:ℝ)(hD:1≤D)(hJet:∀j:ℕ,j≤K+1→‖iteratedFDeriv ℝ j F 0‖≤D^j):
    let f:=rawTopNativeActualSelectedDQExternal432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U q a β e c
    ContDiffAt ℝ K f 0∧∀k:ℕ,k≤K→‖iteratedFDeriv ℝ k f 0‖≤‖rawTopColorCoeffCLM432 c‖*D*(2*D)^k:=by
  intro f
  have he:=rawTopNativeActualSelectedDQTwoStageReceiver432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U q a β hδQ e c
    hδ hsmall hmember hGood F (hF.of_le (by simp)) hSame
  let L:=rawTopColorCoeffCLM432 c
  let W:=rawTopNativeTwoStageRightTrivial432 F b
  have h:=rawTopNativeTwoStageRightTrivialJet432 F b (rawTopNativeActualDirectFineBasisNorm432 (N:=N) q) K hF D hD hJet
  have he':f=ᶠ[𝓝 0] (L∘W):=he
  refine ⟨(L.contDiff.contDiffAt.comp _ h.1).congr_of_eventuallyEq he',?_⟩
  intro k hk
  rw [(he'.iteratedFDeriv (𝕜:=ℝ) k).self_of_nhds]
  exact (L.norm_iteratedFDeriv_comp_left h.1 (x:=0) (n:=k) (by exact_mod_cast hk)).trans
    ((mul_le_mul_of_nonneg_left (h.2 k hk) (norm_nonneg _)).trans_eq (by unfold L;ring))

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualSelectedDQTwoStageReceiver432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualSelectedDQTwoStageJet432
