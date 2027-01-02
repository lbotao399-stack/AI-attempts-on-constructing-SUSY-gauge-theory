import ActualOldNativeSameBorelPhysicalDQValue432
import ActualOldNativeRawFullBondLikelihoodReadLocal432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851
open scoped Matrix BigOperators Matrix.Norms.Operator ContDiff Topology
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

variable (U V:Config N.val)(q:ActualOldDirectCol432 N)
local notation "b"=>actualOldDirectFrameInput432 N q
local notation "Ut" t=>actualOldPhysicalInsertedField432 U (t•b)
local notation "Vt" t=>actualOldPhysicalInsertedField432 V (t•b)
local notation "D" W e=>actualFirstSharedSiteBondRecord432 N M step.L step.J
  (actualOldNativeSameBorelSharedTable432 (hNM:=hNM) T W) step.hL hNM e
variable (a:Site M.val→TagA)(β:Link M.val→TagB)(hδQ:δQ≤1)(e:Link M.val)(c:Fin 3)

include β hδQ in
/-- Original selected DQ from full all-branch physical read roster.
Every independent physical inserted field preserves same reads and raw
predictor and success masks. Thus true same-Borel reference derivative
is identical, with no arbitrary logarithm selector fit. -/
theorem actualOldNativeSameBorelSelectedDQFullReadLocal432
    (hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hmem:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=T.member d)
    (hU:∀ᶠ t:ℝ in 𝓝 0,rawSiteOK432 G (Ut t) e.1∧
      rawSiteOK432 G (Ut t) (advance e.1 e.2)∧rawBondOK432 G (Ut t) a e)
    (hread:∀l∈actualOldNativeRawFullBondReads432 G e,U l=V l):
    actualOldDirectReferenceDQValue432 N U (actualFirstSharedSiteBondRecord432 N M step.L step.J (actualOldNativeSameBorelSharedTable432 (hNM:=hNM) T U) step.hL hNM e) c q=
      actualOldDirectReferenceDQValue432 N V (actualFirstSharedSiteBondRecord432 N M step.L step.J (actualOldNativeSameBorelSharedTable432 (hNM:=hNM) T V) step.hL hNM e) c q:=by
  have hr(t:ℝ):∀l∈actualOldNativeRawFullBondReads432 G e,(Ut t) l=(Vt t) l:=by
    intro l hl
    unfold actualOldPhysicalInsertedField432
    rw [hread l hl]
  have hV:∀ᶠ t:ℝ in 𝓝 0,rawSiteOK432 G (Vt t) e.1∧
      rawSiteOK432 G (Vt t) (advance e.1 e.2)∧rawBondOK432 G (Vt t) a e:=by
    filter_upwards [hU] with t hu
    have hL:∀l∈actualOldNativeRawFullSiteReads432 G e.1,(Ut t) l=(Vt t) l:=fun l h=>hr t l
      (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hR:∀l∈actualOldNativeRawFullSiteReads432 G (advance e.1 e.2),(Ut t) l=(Vt t) l:=fun l h=>hr t l
      (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    exact ⟨(actualOldNativeRawFullSiteTestLocal432 G (Ut t) (Vt t) e.1 hL).mp hu.1,
      (actualOldNativeRawFullSiteTestLocal432 G (Ut t) (Vt t) (advance e.1 e.2) hR).mp hu.2.1,
      (actualOldNativeRawFullBondTestLocal432 G (Ut t) (Vt t) a e (hr t)).mp hu.2.2⟩
  have hQ:(fun t:ℝ=>fundamental (rawPredictor432 G (Ut t) a β hδQ e))=ᶠ[𝓝 0]
      (fun t:ℝ=>fundamental (rawPredictor432 G (Vt t) a β hδQ e)):=
    Eventually.of_forall fun t=>congrArg fundamental (actualOldNativeRawFullPredictorLocal432 G (Ut t) (Vt t) a β hδQ e (hr t))
  have hu:=hU.self_of_nhds
  have hv:=hV.self_of_nhds
  simp only [zero_smul,actualOldPhysicalInsertedFieldZero432] at hu hv
  have hval:=hQ.self_of_nhds
  simp only [zero_smul,actualOldPhysicalInsertedFieldZero432] at hval
  rw [←actualOldNativeSameBorelSelectedDQValue432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
      U q a β hδQ e c hδ hsmall hu.1 hu.2.1 hu.2.2 hmem,
    ←actualOldNativeSameBorelSelectedDQValue432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
      V q a β hδQ e c hδ hsmall hv.1 hv.2.1 hv.2.2 hmem]
  dsimp only
  exact congrArg (fun A:Mat2=>colorCoeff A c) (congrArg₂ (fun A B:Mat2=>A*star B) hQ.deriv_eq hval)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSameBorelSelectedDQFullReadLocal432
