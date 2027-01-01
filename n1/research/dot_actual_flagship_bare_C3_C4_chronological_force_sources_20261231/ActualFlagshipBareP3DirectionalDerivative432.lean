import ActualFlagshipBareP3RowProduct432
import ActualFlagshipBareP3DirectionalGaugeZero432
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Exact scalar derivative of the actual P3 row polynomial.
The required input identities are the literal same-physical-row
quadratic Taylor coefficients and prior ordered three-slot
expansion, not a prescribed derivative or a numerical force. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualFlagshipBareP3DirectionalDerivative432 {Key:Type}
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(read:ActualOrdinaryJointPatchRead432 step data cutF)
    (record:Key→ActualOrdinaryClassicalC3Record N)
    (v w:ActualJointTangent432 N M→ℝ)(B:FirstStationaryPotential M)
    (hProd:∀X:ActualJointTangent432 N M→ℝ,
      actualFlagshipBareJointP3_432 steps step row data cutF record X B=
        (∑ r:ActualJointPositiveRow432 N M,
          (actualFlagshipBareJointPositiveRow432 steps step row data cutF read X r-
           actualFlagshipBarePhysicalNoiseLoad432 step B r)*
          actualFlagshipBareP3RowSecond432 steps step row data cutF read X B r)+
        actualOrdinaryClassicalC3LeadingComplete432 record (fun e=>X (.inl e)))
    (hLin:∀t:ℝ,∀r:ActualJointPositiveRow432 N M,
      actualFlagshipBareJointPositiveRow432 steps step row data cutF read (v+t • w) r=
        actualFlagshipBareJointPositiveRow432 steps step row data cutF read v r+
        t*actualFlagshipBareJointPositiveRow432 steps step row data cutF read w r)
    (hQuad:
      let E:=actualFlagshipBareP3RowSecond432 steps step row data cutF read
      ∀t:ℝ,∀r:ActualJointPositiveRow432 N M,
        E (v+t • w) B r=E v B r+t*(E (v+w) B r-E v B r-E w 0 r)+t^2*E w 0 r)
    (hPrior:
      let A:=fun e=>v (.inl e)
      let H:=fun e=>w (.inl e)
      ∀t:ℝ,actualOrdinaryClassicalC3LeadingComplete432 record (A+t • H)=
        actualOrdinaryClassicalC3LeadingComplete432 record A+
        t*actualOrdinaryClassicalC3ForceComplete record A H+
        t^2*actualOrdinaryClassicalC3ForceComplete record H A+
        t^3*actualOrdinaryClassicalC3LeadingComplete432 record H):
    HasDerivAt (fun t:ℝ=>actualFlagshipBareJointP3_432 steps step row data cutF record
      (v+t • w) B)
      (actualFlagshipBareP3RowDirectional432 steps step row data cutF read record v w B) 0:=by
  let R:=actualFlagshipBareJointPositiveRow432 steps step row data cutF read
  let E:=actualFlagshipBareP3RowSecond432 steps step row data cutF read
  let load:=actualFlagshipBarePhysicalNoiseLoad432 (N:=N) step B
  let D:=fun r=>E (v+w) B r-E v B r-E w 0 r
  let A:=fun e=>v (.inl e)
  let H:=fun e=>w (.inl e)
  let c0:=actualFlagshipBareJointP3_432 steps step row data cutF record v B
  let c1:=actualFlagshipBareP3RowDirectional432 steps step row data cutF read record v w B
  let c2:ℝ:=(∑r:ActualJointPositiveRow432 N M,
    (R v r-load r)*E w 0 r+R w r*D r)+actualOrdinaryClassicalC3ForceComplete record H A
  let c3:ℝ:=(∑r:ActualJointPositiveRow432 N M,R w r*E w 0 r)+
    actualOrdinaryClassicalC3LeadingComplete432 record H
  have he:(fun t:ℝ=>actualFlagshipBareJointP3_432 steps step row data cutF record
      (v+t • w) B)=fun t=>c0+t*c1+t^2*c2+t^3*c3:=by
    funext t
    rw [hProd (v+t • w)]
    change (∑r:ActualJointPositiveRow432 N M,
        (R (v+t • w) r-load r)*E (v+t • w) B r)+
        actualOrdinaryClassicalC3LeadingComplete432 record (A+t • H)=_
    simp_rw [hLin,hQuad,hPrior]
    unfold c0 c1 c2 c3 actualFlagshipBareP3RowDirectional432 D
    rw [hProd v]
    -- Collect the four exact degree coefficients of the finite
    -- physical row product. No numerical differentiation.
    simp_rw [Finset.mul_sum,←Finset.sum_add_distrib]
    rw [show (∑r:ActualJointPositiveRow432 N M,
      (R v r+t*R w r-load r)*(E v B r+t*(E (v+w) B r-E v B r-E w 0 r)+t^2*E w 0 r))=
      ∑r:ActualJointPositiveRow432 N M,
        (R v r-load r)*E v B r+
        t*(R w r*E v B r+(R v r-load r)*(E (v+w) B r-E v B r-E w 0 r))+
        t^2*((R v r-load r)*E w 0 r+R w r*(E (v+w) B r-E v B r-E w 0 r))+
        t^3*(R w r*E w 0 r) by
        apply Finset.sum_congr rfl
        intro r _
        ring]
    simp_rw [Finset.sum_add_distrib,←Finset.mul_sum]
    ring
  rw [he]
  convert ((((hasDerivAt_const 0 c0).add ((hasDerivAt_id 0).mul_const c1)).add
    (((hasDerivAt_id 0).pow 2).mul_const c2)).add
    (((hasDerivAt_id 0).pow 3).mul_const c3)) using 1 <;> norm_num

end Step17Source.Occupied.Marked
