import ActualOldNativePhysicalPauliInsertedCurve432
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
local notation "s" => actualOldNativePhysicalPauliSign432
local notation "D[" U "," e "]" => actualFirstSharedSiteBondRecord432 N M step.L step.J
    (actualOldNativeSameBorelSharedTable432 (hNM:=hNM) T U) step.hL hNM e

theorem actualOldNativePhysicalPauliRawPredictor432(j:Fin 3)(U:Config N.val)(e:Link M.val)
    (hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432):
    rawPredictor432 G (actualOldNativePhysicalPauliField432 j U) a b hδQ e=
      actualOldNativePhysicalPauliHalfTurn432 j*rawPredictor432 G U a b hδQ e*
        (actualOldNativePhysicalPauliHalfTurn432 j)⁻¹:=by
  have hs:=actualOldNativeRawBorelUniformThresholdSpec432
  obtain ⟨h3,hr,hBr,hBπ⟩:=hs.2.2.1 δF hδ hsmall
  exact actualOldNativeSharedRawUniformBondGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    actualOldNativeRawBorelUniformRadius432 hδ hr h3 hBr hBπ (hs.2.2.2 I)
    (fun _=>actualOldNativePhysicalPauliHalfTurn432 j) U a b hδQ e

include b hδQ in
theorem actualOldNativePhysicalPauliDQGauge432(j:Fin 3)(U:Config N.val)(e:Link M.val)
    (q:ActualOldDirectCol432 N)(c:Fin 3)
    (hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hF:δF≤actualOldNativeUniformDeltaF432)
    (hL:rawSiteOK432 G U e.1)(hR:rawSiteOK432 G U (advance e.1 e.2))
    (hBond:rawBondOK432 G U a e)
    (hmember:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=T.member d):
    actualOldDirectReferenceDQValue432 N (actualOldNativePhysicalPauliField432 j U)
      D[actualOldNativePhysicalPauliField432 j U,e] c q=
      s j c*s j q.2*actualOldDirectReferenceDQValue432 N U D[U,e] c q:=by
  let g:=actualOldNativePhysicalPauliHalfTurn432 j
  let U':=actualOldNativePhysicalPauliField432 j U
  have hL':rawSiteOK432 G U' e.1:=
    (actualOldNativeSharedRawSiteOKGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
      (fun _=>g) U e.1).2 hL
  have hR':rawSiteOK432 G U' (advance e.1 e.2):=
    (actualOldNativeSharedRawSiteOKGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
      (fun _=>g) U (advance e.1 e.2)).2 hR
  have hBond':rawBondOK432 G U' a e:=
    (actualOldNativeRawBondOKFullGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
      (fun _=>g) U a hδQ e hδ hF).2 hBond
  have h0:=actualOldNativeSameBorelSelectedDQReentry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    U q a b hδQ e hδ hsmall hL hR hBond hmember
  have h1:=actualOldNativeSameBorelSelectedDQReentry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    U' q a b hδQ e hδ hsmall hL' hR' hBond' hmember
  let P:=fun t:ℝ=>fundamental (rawPredictor432 G (actualOldPhysicalInsertedField432 U (t•actualOldDirectFrameInput432 N q)) a b hδQ e)
  let P':=fun t:ℝ=>fundamental (rawPredictor432 G (actualOldPhysicalInsertedField432 U' (t•actualOldDirectFrameInput432 N q)) a b hδQ e)
  let R:=fun t:ℝ=>P' (s j q.2*t)
  have hp:HasDerivAt P (deriv (actualOldDirectReferencePredictorGerm432 N U D[U,e] q) 0) 0:=h0.2
  have hp':HasDerivAt P' (deriv (actualOldDirectReferencePredictorGerm432 N U' D[U',e] q) 0) 0:=h1.2
  have he:∀t:ℝ,R t=fundamental g*P t*fundamental g⁻¹:=by
    intro t
    change fundamental (rawPredictor432 G (actualOldPhysicalInsertedField432 U' ((s j q.2*t)•actualOldDirectFrameInput432 N q)) a b hδQ e)=_
    rw [actualOldNativePhysicalPauliUnitInsertion432,actualOldNativePhysicalPauliRawPredictor432 (hNM:=hNM)
      T axialDecode member decode δF δQ Cn a b hδQ j _ e hδ hsmall]
    simp [fund_mul,P,g]
  have ht:=actualOldNormalizedConnectorRightTangentGauge432 P R g g _ hp (Eventually.of_forall he)
  have hP:P 0=actualOldDirectReferencePredictorMatrix432 N U D[U,e]:=by
    simpa [P,actualOldPhysicalInsertedFieldZero432] using h0.1
  have hP':P' 0=actualOldDirectReferencePredictorMatrix432 N U' D[U',e]:=by
    simpa [P',actualOldPhysicalInsertedFieldZero432] using h1.1
  have hR0:R 0=P' 0:=by simp [R]
  have hc:=congrArg (fun A:Mat2=>colorCoeff A c) ht
  have hdP:deriv P 0=deriv (actualOldDirectReferencePredictorGerm432 N U D[U,e] q) 0:=by
    unfold deriv
    rw [hp.hasFDerivAt.fderiv]
    simp [deriv]
  have hdP':deriv P' 0=deriv (actualOldDirectReferencePredictorGerm432 N U' D[U',e] q) 0:=by
    unfold deriv
    rw [hp'.hasFDerivAt.fderiv]
    simp [deriv]
  rw [hR0,hP',hP,hdP] at hc
  dsimp [g] at hc
  rw [actualOldNativePhysicalPauliColorCoeff432] at hc
  by_cases hs:j=q.2
  · have hr:R=P':=by funext t;simp [R,actualOldNativePhysicalPauliSign432,hs]
    rw [hr,hdP'] at hc
    simpa [actualOldDirectReferenceDQValue432,actualOldNativePhysicalPauliSign432,hs,U'] using hc
  · have hr:R=fun t:ℝ=>P' (-t):=by funext t;simp [R,actualOldNativePhysicalPauliSign432,hs]
    let d' := deriv (actualOldDirectReferencePredictorGerm432 N U' D[U',e] q) 0
    have hn:HasFDerivAt (fun t:ℝ=>P' (-t)) (ContinuousLinearMap.toSpanSingleton ℝ (-d')) 0:=by
      rw [hasFDerivAt_iff_isLittleOTVS]
      have hh: Tendsto (fun t:ℝ=>-t) (nhds 0) (nhds 0):=by
        simpa using (continuous_neg.continuousAt (x:=(0:ℝ))).tendsto
      have hcomp:=hp'.hasFDerivAt.isLittleOTVS.comp_tendsto hh
      have hz:(-(fun t:ℝ=>-t))=(fun t:ℝ=>t):=by funext t; exact neg_neg t
      simpa only [Function.comp_def,d',neg_smul,smul_neg,sub_zero,neg_zero,ContinuousLinearMap.toSpanSingleton_apply,Pi.neg_apply,neg_neg,sub_neg_eq_add,hz] using hcomp.neg_right
    have hdneg:deriv (fun t:ℝ=>P' (-t)) 0= -d':=by
      unfold deriv
      rw [hn.fderiv]
      simp
    rw [hr,hdneg,neg_mul,actualOldNativePhysicalPauliColorCoeffNeg432] at hc
    dsimp [d'] at hc
    rw [show s j q.2=(-1:ℝ) by simp [actualOldNativePhysicalPauliSign432,hs],mul_neg,mul_one]
    unfold actualOldDirectReferenceDQValue432
    change colorCoeff (deriv (actualOldDirectReferencePredictorGerm432 N U' D[U',e] q) 0*
      star (actualOldDirectReferencePredictorMatrix432 N U' D[U',e])) c=_
    linarith
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalPauliRawPredictor432
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalPauliDQGauge432
