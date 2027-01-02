import ActualOldNativeBareFlatHTColor432
import ActualOldNativeFiberPureColor432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualRepairedGaugeFrame851
open B7ActualOldPhysicalConjugation B7ActualOldPhysicalColorGauge
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
variable {n:ℕ}[NeZero n]
theorem actualOldNativeBarePureHColor432(cut:NativeSite n)(g:Site n→SU2)(x y:Site n)(s t:Fin 4):
    actualOldNativeFiberColorBlock432 (actualOldNativeBareSiteBlock432 (actualOldNativeBareCutH432 cut (gaugeFrame g (fun _=>1))) x y) s t =
      actualOldNativeBareFlatH432 cut (x,s) (y,t) • adMatrix (g x*(g y)⁻¹) := by
  rw [actualOldNativeBareCutHGauge432,actualOldNativeBareFlatHColor432,actualOldNativeFiberPureColor432]

theorem actualOldNativeBarePureTColor432(cut:NativeSite n)(g:Site n→SU2)(x y:Site n)(s t:Fin 4):
    actualOldNativeFiberColorBlock432 (actualOldNativeBareSiteBlock432 (actualOldNativeBareCutSlack432 cut (gaugeFrame g (fun _=>1))) x y) s t =
      actualOldNativeBareFlatT432 cut (x,s) (y,t) • adMatrix (g x*(g y)⁻¹) := by
  rw [actualOldNativeBareCutSlackGauge432,actualOldNativeBareFlatTColor432,actualOldNativeFiberPureColor432]

theorem actualOldNativeBarePureCappedColor432(cut:NativeSite n)(g:Site n→SU2)(k:ℕ)(x y:Site n)(s t:Fin 4):
    actualOldNativeFiberColorBlock432 (actualOldNativeBareSiteBlock432 (actualOldNativeBareCutCappedPower432 cut (gaugeFrame g (fun _=>1)) k) x y) s t =
      actualOldNativeBareFlatCappedSpin432 cut k (x,s) (y,t) • adMatrix (g x*(g y)⁻¹) := by
  rw [actualOldNativeBareCappedPowerGaugeBlock432,actualOldNativeBareFlatCappedColor432,
    ←actualOldNativeBareFiberGaugeConj432,actualOldNativeFiberPureColor432]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBarePureHColor432
#print axioms Step17Source.Occupied.Marked.actualOldNativeBarePureTColor432
#print axioms Step17Source.Occupied.Marked.actualOldNativeBarePureCappedColor432
