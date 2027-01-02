import B7ActualOldOriginalWilsonMajoranaGaugeConjugation432
import B7ActualOldPhysicalShiftFullGauge432
import ActualOldNativeBareCutHullLocalRecovered432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualRepairedGaugeFrame851
open B7ActualOldPhysicalConjugation B7ActualOldPhysicalColorGauge
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
variable {n:ℕ}[NeZero n]

theorem actualOldNativeBareCutShiftPhysical432(cut:NativeSite n)(U:Config n)(μ:Fin 4):
    actualOldNativeBareCutShift432 cut U μ=
      actualPhysicalShift n μ (fun x=>U (x,μ)) (fun x=>if toNativeSite x μ=cut μ then -1 else 1):=by
  ext i j
  rw [actualPhysicalShift_apply]
  rfl

theorem actualOldNativeBareCutShiftGauge432(cut:NativeSite n)(g:Site n→SU2)(U:Config n)(μ:Fin 4):
    actualOldNativeBareCutShift432 cut (gaugeFrame g U) μ=
      physicalGaugeConj n g (actualOldNativeBareCutShift432 cut U μ):=by
  rw [actualOldNativeBareCutShiftPhysical432,actualOldNativeBareCutShiftPhysical432]
  unfold physicalGaugeConj
  rw [gaugeConj_apply]
  exact actualPhysicalShift_congr n μ (fun x=>U (x,μ)) g (fun x=>if toNativeSite x μ=cut μ then -1 else 1)

theorem actualOldNativeBareCutHGauge432(cut:NativeSite n)(g:Site n→SU2)(U:Config n):
    actualOldNativeBareCutH432 cut (gaugeFrame g U)=physicalGaugeConj n g (actualOldNativeBareCutH432 cut U):=by
  change wilsonHFromShift n (fun μ=>actualOldNativeBareCutShift432 cut (gaugeFrame g U) μ)=
    physicalGaugeConj n g (wilsonHFromShift n (fun μ=>actualOldNativeBareCutShift432 cut U μ))
  simp_rw [actualOldNativeBareCutShiftGauge432]
  exact wilsonHFromShift_congr n g _

theorem actualOldNativeBareCutSlackGauge432(cut:NativeSite n)(g:Site n→SU2)(U:Config n):
    actualOldNativeBareCutSlack432 cut (gaugeFrame g U)=physicalGaugeConj n g (actualOldNativeBareCutSlack432 cut U):=by
  unfold actualOldNativeBareCutSlack432
  rw [actualOldNativeBareCutHGauge432]
  exact (gaugeConj_slack _ _ _ _ _ _).symm

theorem actualOldNativeBareCutSlackPowerGauge432(cut:NativeSite n)(g:Site n→SU2)(U:Config n)(k:ℕ):
    (actualOldNativeBareCutSlack432 cut (gaugeFrame g U))^k=
      physicalGaugeConj n g ((actualOldNativeBareCutSlack432 cut U)^k):=by
  rw [actualOldNativeBareCutSlackGauge432]
  exact (gaugeConj_pow _ _ _ _ _ _ _).symm
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBareCutHGauge432
#print axioms Step17Source.Occupied.Marked.actualOldNativeBareCutSlackPowerGauge432
