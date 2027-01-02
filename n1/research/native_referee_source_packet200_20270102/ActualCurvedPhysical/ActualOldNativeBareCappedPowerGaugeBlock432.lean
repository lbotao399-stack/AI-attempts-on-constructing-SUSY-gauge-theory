import ActualOldNativeBareSiteHSsqGauge432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualRepairedGaugeFrame851
open B7ActualOldPhysicalConjugation
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
variable {n:ℕ}[NeZero n]

theorem actualOldNativeBareCappedSiteBlockRead432(k:ℕ)(A:Op n)(x y:Site n):
    actualOldNativeBareSiteBlock432 (actualOldNativeBareCappedBlocks432 k A) x y=
      (actualOldNativeBareBlockProfile432 (actualOldNativeBareSiteBlockHSsq432 A x y/
        actualOldNativeBareBlockScale432 k):ℂ) • actualOldNativeBareSiteBlock432 A x y:=by
  rfl

theorem actualOldNativeBareCappedGaugeBlock432(k:ℕ)(g:Site n→SU2)(A:Op n)(x y:Site n):
    actualOldNativeBareSiteBlock432 (actualOldNativeBareCappedBlocks432 k (physicalGaugeConj n g A)) x y=
      actualOldNativeBareFiberGauge432 g x*actualOldNativeBareSiteBlock432 (actualOldNativeBareCappedBlocks432 k A) x y*
        (actualOldNativeBareFiberGauge432 g y)ᴴ:=by
  rw [actualOldNativeBareCappedSiteBlockRead432,actualOldNativeBareSiteHSsqGauge432,
    actualOldNativeBareFiberGaugeConj432,actualOldNativeBareCappedSiteBlockRead432]
  rw [mul_smul_comm,smul_mul_assoc]

theorem actualOldNativeBareCappedPowerGaugeBlock432(cut:NativeSite n)(g:Site n→SU2)(U:Config n)(k:ℕ)(x y:Site n):
    actualOldNativeBareSiteBlock432 (actualOldNativeBareCutCappedPower432 cut (gaugeFrame g U) k) x y=
      actualOldNativeBareFiberGauge432 g x*actualOldNativeBareSiteBlock432 (actualOldNativeBareCutCappedPower432 cut U k) x y*
        (actualOldNativeBareFiberGauge432 g y)ᴴ:=by
  unfold actualOldNativeBareCutCappedPower432
  rw [actualOldNativeBareCutSlackPowerGauge432]
  exact actualOldNativeBareCappedGaugeBlock432 k g _ x y
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBareCappedPowerGaugeBlock432
