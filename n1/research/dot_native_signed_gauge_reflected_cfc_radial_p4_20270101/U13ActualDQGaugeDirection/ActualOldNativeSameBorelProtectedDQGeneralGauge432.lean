import ActualOldNativePhysicalPauliInsertedCurve432
import ActualOldDirectDQColorGaugeRebound432
import ActualOldNativeSameBorelSelectedDQDirection432
import ActualOldDQOutputColorGaugeRebound432
import ActualOldNativeRawReverseLikelihoodGauge432
import ActualOldNormalizedConnectorRightTangentGauge432
import Mathlib.Analysis.Calculus.Deriv.Shift
/-! Exact actual direct DQ sign covariance, from the original raw
predictor on its true successful branches and the same original
Borel-selected physical derivative reentry on BOTH gauges. We do
not assume separately chosen logarithm banks are equal. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativePathJetPrice851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualRepairCompatiblePair851
open scoped Matrix BigOperators
open Filter
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
variable (a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
local notation "D[" U "," e "]" => actualFirstSharedSiteBondRecord432 N M step.L step.J
    (actualOldNativeSameBorelSharedTable432 (hNM:=hNM) T U) step.hL hNM e


include b hδQ in
theorem actualOldNativeSameBorelProtectedDQGeneralGauge432(g:Site N.val→SU2)(U:Config N.val)(e:Link M.val)
    (z:ActualFrameInput N.val)(c:Fin 3)
    (hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hL:rawSiteOK432 G U e.1)(hR:rawSiteOK432 G U (advance e.1 e.2))
    (hBond:rawBondOK432 G U a e)
    (hmember:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=T.member d):
    actualOldDirectProtectedColor432 N U D[U,e] z c=
      ∑k:Fin 3,adjColor ((g (fineCenter step.L step.hL hNM e.1))⁻¹) c k*
        actualOldDirectProtectedColor432 N (actualOldLocalGaugeField432 g U)
          D[actualOldLocalGaugeField432 g U,e] (actualOldFrameInputGauge432 g z) k:=by
  let U':=actualOldLocalGaugeField432 g U
  let l:=g (fineCenter step.L step.hL hNM e.1)
  let r:=g (fineCenter step.L step.hL hNM (advance e.1 e.2))
  let z':=actualOldFrameInputGauge432 g z
  have hF:δF≤actualOldNativeUniformDeltaF432:=hsmall
  have hL':rawSiteOK432 G U' e.1:=
    (actualOldNativeSharedRawSiteOKGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn g U e.1).2 hL
  have hR':rawSiteOK432 G U' (advance e.1 e.2):=
    (actualOldNativeSharedRawSiteOKGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn g U (advance e.1 e.2)).2 hR
  have hBond':rawBondOK432 G U' a e:=
    (actualOldNativeRawBondOKFullGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn g U a hδQ e hδ hF).2 hBond
  have h0:=actualOldNativeSameBorelSelectedDQDirection432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    U z a b hδQ e hδ hsmall hL hR hBond hmember
  have h1:=actualOldNativeSameBorelSelectedDQDirection432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    U' z' a b hδQ e hδ hsmall hL' hR' hBond' hmember
  let P:=fun t:ℝ=>fundamental (rawPredictor432 G (actualOldPhysicalInsertedField432 U (t•z)) a b hδQ e)
  let P':=fun t:ℝ=>fundamental (rawPredictor432 G (actualOldPhysicalInsertedField432 U' (t•z')) a b hδQ e)
  have hp:HasDerivAt P (deriv (actualOldDirectProtectedGerm432 N U D[U,e] z) 0) 0:=h0.2
  have hp':HasDerivAt P' (deriv (actualOldDirectProtectedGerm432 N U' D[U',e] z') 0) 0:=h1.2
  have hs:=actualOldNativeRawBorelUniformThresholdSpec432
  obtain ⟨h3,hr,hBr,hBπ⟩:=hs.2.2.1 δF hδ hsmall
  have he:∀t:ℝ,P' t=fundamental l*P t*fundamental r⁻¹:=by
    intro t
    change fundamental (rawPredictor432 G (actualOldPhysicalInsertedField432 U' (t•z')) a b hδQ e)=_
    have hi:=actualOldNativePhysicalInsertedGauge432 g U (t•z)
    rw [actualOldFrameInputGaugeSmul432] at hi
    change actualOldPhysicalInsertedField432 U' (t•z')=actualOldLocalGaugeField432 g (actualOldPhysicalInsertedField432 U (t•z)) at hi
    rw [hi,actualOldNativeSharedRawUniformBondGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
      actualOldNativeRawBorelUniformRadius432 hδ hr h3 hBr hBπ (hs.2.2.2 I) g _ a b hδQ e]
    simp [fund_mul,P,l,r]
  have ht:=actualOldNormalizedConnectorRightTangentGauge432 P P' l r _ hp (Eventually.of_forall he)
  have hP:P 0=actualOldDirectProtectedGerm432 N U D[U,e] z 0:=by
    have hh:=h0.1
    simpa [P,actualOldPhysicalInsertedFieldZero432,actualOldDirectProtectedGerm432,actualOldDirectReferencePredictorMatrix432] using hh
  have hP':P' 0=actualOldDirectProtectedGerm432 N U' D[U',e] z' 0:=by
    have hh:=h1.1
    simpa [P',actualOldPhysicalInsertedFieldZero432,actualOldDirectProtectedGerm432,actualOldDirectReferencePredictorMatrix432] using hh
  have hdP:deriv P 0=deriv (actualOldDirectProtectedGerm432 N U D[U,e] z) 0:=by
    unfold deriv;rw [hp.hasFDerivAt.fderiv];simp [deriv]
  have hdP':deriv P' 0=deriv (actualOldDirectProtectedGerm432 N U' D[U',e] z') 0:=by
    unfold deriv;rw [hp'.hasFDerivAt.fderiv];simp [deriv]
  unfold actualOldDirectProtectedColor432
  change colorCoeff (deriv (actualOldDirectProtectedGerm432 N U D[U,e] z) 0*
    star (actualOldDirectProtectedGerm432 N U D[U,e] z 0)) c=
    ∑k:Fin 3,adjColor l⁻¹ c k*colorCoeff (deriv (actualOldDirectProtectedGerm432 N U' D[U',e] z') 0*
      star (actualOldDirectProtectedGerm432 N U' D[U',e] z' 0)) k
  rw [←hdP,←hP,←hdP',←hP',←actualOldColorCoeffConjugateInverse432,ht]
  rw [show fundamental l⁻¹*(fundamental l*(deriv P 0*star (P 0))*fundamental l⁻¹)*fundamental l=
      (fundamental l⁻¹*fundamental l)*(deriv P 0*star (P 0))*(fundamental l⁻¹*fundamental l) by noncomm_ring,
      actualOldFundProductInv432,one_mul,mul_one]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSameBorelProtectedDQGeneralGauge432
