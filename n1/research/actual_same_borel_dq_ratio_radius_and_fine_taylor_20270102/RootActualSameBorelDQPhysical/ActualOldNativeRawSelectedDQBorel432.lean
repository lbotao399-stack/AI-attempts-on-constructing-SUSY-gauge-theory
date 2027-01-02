import ActualOldNativeRawUniformSelectedMaskBorel432
import ActualOldNativeRawSelectedDerivativeExists432
import ActualOldSelectedMatrixDerivativeBorel432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851
open scoped Matrix BigOperators Matrix.Norms.Operator ContDiff Topology
open Filter
set_option maxHeartbeats 300000
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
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
variable (q:ActualOldDirectCol432 N)
local notation "b" => actualOldDirectFrameInput432 N q
variable (a:Site M.val→TagA)(β:Link M.val→TagB)(hδQ:δQ≤1)(e:Link M.val)

def actualOldNativeRawPredictorMatrixGerm432(U:Config N.val)(t:ℝ):Mat2:=
  fundamental (rawPredictor432 G (actualOldPhysicalInsertedField432 U (t • b)) a β hδQ e)

theorem actualOldNativeRawPredictorMatrixGermBorel432(t:ℝ)
    (hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432):
    Measurable (fun U:Config N.val=>actualOldNativeRawPredictorMatrixGerm432
      (hNM:=hNM) T axialDecode member decode δF δQ Cn q a β hδQ e U t):=by
  have hU:Measurable (fun U:Config N.val=>actualOldPhysicalInsertedField432 U (t • b)):=by
    apply measurable_pi_iff.mpr
    intro e
    unfold actualOldPhysicalInsertedField432
    exact measurable_const.mul (measurable_pi_apply e)
  have hP:Measurable (fun U:Config N.val=>rawPredictor432 G
      (actualOldPhysicalInsertedField432 U (t • b)) a β hδQ):=
    (actualOldNativeRawPredictorUniformBorel432 (hNM:=hNM) T axialDecode member decode
      δF δQ Cn a β hδQ hδ hsmall).comp hU
  exact actualOldCompactFundamentalContinuous432.measurable.comp ((measurable_pi_apply e).comp hP)

theorem actualOldNativeRawSelectedDQBorel432(color:Fin 3)
    (hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hmember:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=T.member d):
    Measurable (fun U:Config N.val=>
      if rawSiteOK432 G U e.1∧rawSiteOK432 G U (advance e.1 e.2)∧rawBondOK432 G U a e
      then colorCoeff
        (deriv (actualOldNativeRawPredictorMatrixGerm432 (hNM:=hNM) T axialDecode member decode
           δF δQ Cn q a β hδQ e U) 0*star (fundamental (rawPredictor432 G U a β hδQ e))) color
      else 0):=by
  classical
  let S:={U:Config N.val|rawSiteOK432 G U e.1∧rawSiteOK432 G U (advance e.1 e.2)∧rawBondOK432 G U a e}
  have hS:MeasurableSet S:=actualOldNativeRawSelectedMaskUniformBorel432 (hNM:=hNM) T axialDecode member decode
    δF δQ Cn a e hδ hsmall
  let P:=actualOldNativeRawPredictorMatrixGerm432 (hNM:=hNM) T axialDecode member decode
    δF δQ Cn q a β hδQ e
  have hP:∀t:ℝ,Measurable (fun U=>P U t):=fun t=>
    actualOldNativeRawPredictorMatrixGermBorel432 (hNM:=hNM) T axialDecode member decode
      δF δQ Cn q a β hδQ e t hδ hsmall
  have hd:∀U∈S,∃d:Mat2,HasDerivAt (P U) d 0:=by
    intro U hU
    exact actualOldNativeRawSelectedDerivativeExists432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U q
      a β hδQ e hδ hsmall hU.1 hU.2.1 hU.2.2 hmember
  let Q':=fun U=>if U∈S then deriv (P U) 0 else 0
  have hQ':Measurable Q':=by
    convert actualOldSelectedMatrixDerivativeBorel432 P S hS hP hd using 1
    funext U
    by_cases hu:U∈S <;> simp [Q',hu]
  have hM:Measurable (fun U=>Q' U*star (P U 0)):=hQ'.mul (continuous_star.measurable.comp (hP 0))
  have h0:∀U:Config N.val,P U 0=fundamental (rawPredictor432 G U a β hδQ e):=by
    intro U
    simp [P,actualOldNativeRawPredictorMatrixGerm432,actualOldPhysicalInsertedFieldZero432]
  have he:(fun U:Config N.val=>
      if rawSiteOK432 G U e.1∧rawSiteOK432 G U (advance e.1 e.2)∧rawBondOK432 G U a e
      then colorCoeff (deriv (P U) 0*star (fundamental (rawPredictor432 G U a β hδQ e))) color
      else 0)=fun U=>colorCoeff (Q' U*star (P U 0)) color:=by
    funext U
    by_cases hk:U∈S
    · have hk':rawSiteOK432 G U e.1∧rawSiteOK432 G U (advance e.1 e.2)∧rawBondOK432 G U a e:=hk
      simp [hk,hk',Q',h0]
    · have hk':¬(rawSiteOK432 G U e.1∧rawSiteOK432 G U (advance e.1 e.2)∧rawBondOK432 G U a e):=hk
      simp [hk,hk',Q',colorCoeff,traceReal]
  have hM':Measurable (fun U=>colorCoeff (Q' U*star (P U 0)) color):=
    actualOldSelectedMatrixColorCoeffBorel432 _ hM color
  rw [←he] at hM'
  convert hM' using 1
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawSelectedDQBorel432
