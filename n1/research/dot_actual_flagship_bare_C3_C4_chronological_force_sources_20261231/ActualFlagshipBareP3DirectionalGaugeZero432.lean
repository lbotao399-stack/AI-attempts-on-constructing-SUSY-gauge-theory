import ActualFlagshipBareMixedCovarianceRow432
import ActualFlagshipBareJointGauge432

/-! Exact actual finite row mixed-Ward receiver. The only remaining
source equality hMixed is coefficient equality of the explicit
actual physical nonlinear gauge transformation on the true
curvature/ell/noise row, not an assumed numerical force Ward. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualFlagshipBareP3DirectionalGaugeZero432 {Key:Type}
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualBareUniformRowChoice432 J κmin row)
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (hL':1<step.L)(hOdd':step.L%2=1)(hJ':0<step.J)(hκ':0<step.κ)
    (cutC:Paper.Lattice M)(cutF:Paper.Lattice N)(lift:I→LiftVector)(r0:I)
    (σ:Paper.Lattice M→FrameOrder)
    (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
      lift x=actualFirstVariableOffset step.L step.J d)
    (read:ActualOrdinaryJointPatchRead432 step
      (actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover) cutF)
    (record:Key→ActualOrdinaryClassicalC3Record N)(B:FirstStationaryPotential M)
    (u:ActualJointGaugeSite432 N→ℝ)
    (hMixed:
      let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
      let V:=actualFlagshipBareStationaryTangent432 steps step B
      let R:=actualOrdinaryJointRtot432 step data cutF read u
      let b:=actualFlagshipMixedGaugeJoint432 step data cutF read V u
      let E1:=actualFlagshipBareJointPositiveRow432 steps step row data cutF read
      let E2:=actualFlagshipBareP3RowSecond432 steps step row data cutF read
      ∀r:ActualJointPositiveRow432 N M,
        E2 (V+R) B r-E2 V B r-E2 R 0 r+E1 b r=
          actualFlagshipBareMixedCovarianceRow432 steps step row data cutF read V u r):
    let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
    let V:=actualFlagshipBareStationaryTangent432 steps step B
    actualFlagshipBareP3RowDirectional432 steps step row data cutF read record V
      (actualOrdinaryJointRtot432 step data cutF read u) B=0:=by
  dsimp only at hMixed ⊢
  let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
  let V:=actualFlagshipBareStationaryTangent432 steps step B
  let R:=actualOrdinaryJointRtot432 step data cutF read u
  let b:=actualFlagshipMixedGaugeJoint432 step data cutF read V u
  let E1:=actualFlagshipBareJointPositiveRow432 steps step row data cutF read
  let E2:=actualFlagshipBareP3RowSecond432 steps step row data cutF read
  let load:=actualFlagshipBarePhysicalNoiseLoad432 (N:=N) step B
  let C:=actualFlagshipBareMixedCovarianceRow432 steps step row data cutF read V u
  have hR:E1 R=0:=actualFlagshipBareJointPositiveRowsGauge432 steps step row hNM
    cutC cutF lift r0 σ hcover read u
  have hP:actualOrdinaryClassicalC3ForceComplete record
      (fun e=>V (.inl e)) (fun e=>R (.inl e))=0:=
    actualClassicalC3ForceCompleteGauge432 record _ u
  have hStat:(∑ r:ActualJointPositiveRow432 N M,E1 b r*(E1 V r-load r))=0:=
    actualFlagshipBareStationaryAllRealTests432 J steps hA hJ κmin hmin hκ row hRow
      step hNM hL' hOdd' hJ' hκ' cutC cutF lift r0 σ hcover read B b
  have hCov:(∑ r:ActualJointPositiveRow432 N M,(E1 V r-load r)*C r)=0:=
    actualFlagshipBareMixedCovarianceDotZero432 steps step row data cutF read V B u
  change (∑ r:ActualJointPositiveRow432 N M,
    E1 R r*E2 V B r+(E1 V r-load r)*
      (E2 (V+R) B r-E2 V B r-E2 R 0 r))+
      actualOrdinaryClassicalC3ForceComplete record
        (fun e=>V (.inl e)) (fun e=>R (.inl e))=0
  rw [hR,hP,add_zero]
  simp only [Pi.zero_apply,zero_mul,zero_add]
  have he:∀r:ActualJointPositiveRow432 N M,
      (E1 V r-load r)*(E2 (V+R) B r-E2 V B r-E2 R 0 r)=
      (E1 V r-load r)*C r-E1 b r*(E1 V r-load r):=by
    intro r
    have hh:E2 (V+R) B r-E2 V B r-E2 R 0 r+E1 b r=C r:=hMixed r
    rw [show E2 (V+R) B r-E2 V B r-E2 R 0 r=C r-E1 b r by linarith only [hh]]
    ring
  simp_rw [he,Finset.sum_sub_distrib,hCov,hStat,sub_self]

end Step17Source.Occupied.Marked
