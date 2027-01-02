import ActualOldNativeCanonicalRatioFieldReadRadius432
import ActualOldNativeRatioCoverStageNumeric432
/-! Original actual physical determining cover radius on the true T0
schedule P=(J+3)L and fixed selector delay proportional to r. The
output enlarged b radius is explicitly chosen before field values; its
site-root count is polynomial in r (not exp in physical volume). -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
noncomputable section
set_option maxHeartbeats 1000000

def actualOldNativeCanonicalRatioCoverRadius432(step:ActualOrdinaryHistoryStep)(cut P:ℕ)(r Ds:ℝ):ℝ:=
  let B:=actualOldNativeCanonicalRowSupportRadius432 (step:=step) cut P
  3*B+2*(r/10+2)+actualOldNativeCanonicalRowFieldValueRadius432 step cut P Ds B

def actualOldNativeCanonicalRatioCoverBall432(step:ActualOrdinaryHistoryStep)(cut P:ℕ)(r Ds:ℝ):ℕ:=
  ⌈actualOldNativeCanonicalRatioCoverRadius432 step cut P r Ds⌉₊

theorem actualOldNativeCanonicalRatioCoverStageRadius432(step:ActualOrdinaryHistoryStep)(cut:ℕ)(r Ds Cds:ℝ)
    (hr:0≤r)(hDs:0≤Ds)(hC:0≤Cds)(hd:Ds≤Cds*(1+r))(hcut:(cut:ℝ)≤(step.L:ℝ)*r):
    let P:=(step.J+3)*step.L
    let b:=actualOldNativeCanonicalRatioCoverBall432 step cut P r Ds
    let C:=100+100*((step.J+3:ℕ):ℝ)+10*Cds
    actualOldNativeCanonicalRatioCoverRadius432 step cut P r Ds≤(b:ℝ)∧
      (b:ℝ)≤C*(1+r):=by
  exact actualOldNativeRatioCoverStageNumeric432 step.L step.J cut step.hL r Ds Cds hr hDs hC hd hcut
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalRatioCoverStageRadius432
