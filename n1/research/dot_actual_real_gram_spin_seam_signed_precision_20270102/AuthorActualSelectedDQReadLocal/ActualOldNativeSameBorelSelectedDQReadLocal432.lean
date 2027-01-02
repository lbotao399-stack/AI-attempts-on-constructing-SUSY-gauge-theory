import ActualOldNativeSameBorelPhysicalDQValue432
import ActualOldNativeRawGoodBondReadRoster432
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
local notation "Ut" t:arg =>actualOldPhysicalInsertedField432 U (t•b)
local notation "Vt" t:arg =>actualOldPhysicalInsertedField432 V (t•b)
local notation "D" W:arg e:arg =>actualFirstSharedSiteBondRecord432 N M step.L step.J
  (actualOldNativeSameBorelSharedTable432 (hNM:=hNM) T W) step.hL hNM e
variable (a:Site M.val→TagA)(β:Link M.val→TagB)(hδQ:δQ≤1)(e:Link M.val)(c:Fin 3)

include β hδQ

/-- Locality of the actual selected direct DQ via the exact original
right-trivialized raw predictor derivative, not by assuming a Borel
choice of complete logs is field-local. Both actual successful branches
remain valid along the independent physical fine strike. -/
theorem actualOldNativeSameBorelSelectedDQReadLocal432
    (hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hmem:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=T.member d)
    (hU:∀ᶠ t:ℝ in 𝓝 0,rawSiteOK432 G (Ut t) e.1∧
      rawSiteOK432 G (Ut t) (advance e.1 e.2)∧rawBondOK432 G (Ut t) a e)
    (hV:∀ᶠ t:ℝ in 𝓝 0,rawSiteOK432 G (Vt t) e.1∧
      rawSiteOK432 G (Vt t) (advance e.1 e.2)∧rawBondOK432 G (Vt t) a e)
    (hp:∀y,(y=e.1∨y=advance e.1 e.2)→∀i j o,
      ∀l∈actualRouteReads ((G).site y i) ((G).pairPath y i j o),U l=V l)
    (hl:∀j:TagB,∀l∈actualRouteReads ((G).site e.1 ((G).sampleLeft e j))
      (List.replicate (G).L (.inl e.2)),U l=V l):
    actualOldDirectReferenceDQValue432 N U (D U e) c q=
      actualOldDirectReferenceDQValue432 N V (D V e) c q:=by
  have he(t:ℝ)(l:Link N.val)(hh:U l=V l):(Ut t) l=(Vt t) l:=by
    unfold actualOldPhysicalInsertedField432
    rw [hh]
  have hQ:(fun t:ℝ=>fundamental (rawPredictor432 G (Ut t) a β hδQ e))=ᶠ[𝓝 0]
      (fun t:ℝ=>fundamental (rawPredictor432 G (Vt t) a β hδQ e)):=by
    filter_upwards [hU,hV] with t hu hv
    exact congrArg fundamental (actualOldNativeRawSuccessfulBondReadLocal432 G (Ut t) (Vt t)
      a β hδQ e hu.1 hu.2.1 hv.1 hv.2.1 hu.2.2 hv.2.2
      (fun y hy i j o l h=>he t l (hp y hy i j o l h))
      (fun j l h=>he t l (hl j l h)))
  have hu:=hU.self_of_nhds
  have hv:=hV.self_of_nhds
  simp only [zero_smul,actualOldPhysicalInsertedFieldZero432] at hu hv
  have hval:=hQ.self_of_nhds
  simp only [zero_smul,actualOldPhysicalInsertedFieldZero432] at hval
  let fU:=fun t:ℝ=>fundamental (rawPredictor432 G (Ut t) a β hδQ e)
  let fV:=fun t:ℝ=>fundamental (rawPredictor432 G (Vt t) a β hδQ e)
  let mU:=fundamental (rawPredictor432 G U a β hδQ e)
  let mV:=fundamental (rawPredictor432 G V a β hδQ e)
  have hd:deriv fU 0=deriv fV 0:=hQ.deriv_eq
  have hm:mU=mV:=hval
  have hUeq:colorCoeff (deriv fU 0*star mU) c=actualOldDirectReferenceDQValue432 N U (D U e) c q:=
    actualOldNativeSameBorelSelectedDQValue432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
      U q a β hδQ e c hδ hsmall hu.1 hu.2.1 hu.2.2 hmem
  have hVeq:colorCoeff (deriv fV 0*star mV) c=actualOldDirectReferenceDQValue432 N V (D V e) c q:=
    actualOldNativeSameBorelSelectedDQValue432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
      V q a β hδQ e c hδ hsmall hv.1 hv.2.1 hv.2.2 hmem
  exact hUeq.symm.trans ((congrArg (fun d:Mat2=>colorCoeff (d*star mU) c) hd).trans
    ((congrArg (fun m:Mat2=>colorCoeff (deriv fV 0*star m) c) hm).trans hVeq))

theorem actualOldNativeSameBorelSelectedDQCompleteReadLocal432
    (hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hmem:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=T.member d)
    (hU:∀ᶠ t:ℝ in 𝓝 0,rawSiteOK432 G (Ut t) e.1∧
      rawSiteOK432 G (Ut t) (advance e.1 e.2)∧rawBondOK432 G (Ut t) a e)
    (hread:∀l∈actualOldNativeRawGoodBondReads432 G e,U l=V l):
    actualOldDirectReferenceDQValue432 N U (D U e) c q=
      actualOldDirectReferenceDQValue432 N V (D V e) c q:=by
  have hV:∀ᶠ t:ℝ in 𝓝 0,rawSiteOK432 G (Vt t) e.1∧
      rawSiteOK432 G (Vt t) (advance e.1 e.2)∧rawBondOK432 G (Vt t) a e:=by
    filter_upwards [hU] with t hu
    apply actualOldNativeRawGoodBondTestReadLocal432 G (Ut t) (Vt t) a e _ hu
    intro l hl
    unfold actualOldPhysicalInsertedField432
    rw [hread l hl]
  exact actualOldNativeSameBorelSelectedDQReadLocal432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    U V q a β hδQ e c hδ hsmall hmem hU hV
    (fun y hy i j o l h=>hread l (actualOldNativeRawGoodBondPairReads432 G e y hy i j o l h))
    (fun j l h=>hread l (actualOldNativeRawGoodBondLineReads432 G e j l h))


end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSameBorelSelectedDQReadLocal432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSameBorelSelectedDQCompleteReadLocal432
