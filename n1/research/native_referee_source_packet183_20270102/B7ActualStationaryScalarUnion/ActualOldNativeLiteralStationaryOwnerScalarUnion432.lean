import ActualOldNativeLiteralStationaryOwnerNumericalStage432
import ActualOldNativeLiteralStationaryT0JointAdmission432
import ActualOldNativeLiteralStationaryRadiusCurve432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option quotPrecheck false
set_option maxRecDepth 4096
/-- Joint original scalar stage at exactly s=log y, x=exp s-ell.
The same literal actual stationary record drives BOTH affected/flag price
and delayed local/annular price; no independent r,t,tc or macro envelope.
The before-period L/W thresholds are the original explicit scalar admissions. -/
noncomputable abbrev actualOldNativeLiteralStationaryOwnerScalarUnion432 :=
  fun (step:ActualOrdinaryHistoryStep)(J0:ℕ)(κmin D0:ℝ)
    (bf bc Rsel Wth δQ Cn δc δ cchart cfrozen dchart δF:ℝ)
    (hL:1≤step.L)(hκmin:0<κmin)(hκs:κmin≤step.κ)
    (hbf:0<bf)(hbc:0≤bc)(hW:0<Wth)(hδQ:0<δQ)(hCn:0≤Cn)(hδc:0<δc)
    (hCnCap:Cn≤actualOldT0BoxCnCap432 step.J*(step.L:ℝ))
    (hδ:0<δ)(hcchart:0<cchart)(hcfrozen:0<cfrozen)(hd:0<dchart)(hSel:0<Rsel)(hF:0<δF)
    (hcdF:0<(actualOldNativeC3CompleteScheduledRow432 J0 step.J κmin D0).cdfine)
    (hcdc:0<(actualOldNativeC3CompleteScheduledRow432 J0 step.J κmin D0).cdout)
    (hbcCap:bc≤(actualOldNativeC3CompleteScheduledRow432 J0 step.J κmin D0).cdout/8)
    (hη:0<actualOldNativeScheduledFiveRate432 J0 step.J κmin D0)
    (hKf:0≤actualOldNativeScheduledMfCap432 J0 step.J κmin D0)
    (hKn:0≤actualOldNativeScheduledMnCap432 J0 step.J κmin D0)
    (hKnative:0≤actualOldNativeScheduledNCap432 J0 step.J κmin D0)
    (hKe:0≤actualOldHistUniformEllCap432 J0 κmin (actualOldNativeC3CompleteScheduledRow432 J0 step.J κmin D0))
    (hKec:0≤actualOldHistUniformEllCap432 step.J κmin (actualOldNativeScheduledOutEllRow432 J0 step.J κmin D0)) =>
  let hJ:=actualOldNativeLiteralStationaryT0JointAdmission432 step bf bc Rsel δF δQ δ Wth cchart cfrozen dchart hF hδQ hd
  let R0:=Classical.choose hJ
  let hJ0:=Classical.choose_spec hJ
  let R:=Classical.choose hJ0
  let hJR:=Classical.choose_spec hJ0
  let Cd:=Classical.choose hJR
  let hJC:=Classical.choose_spec hJR
  let hNum:=actualOldNativeLiteralStationaryOwnerNumericalStage432 step J0 κmin D0 bf bc Rsel Wth δQ Cn δc δ cchart cfrozen Cd δF
    hL hκmin hκs hbf hbc hW hδQ hCn hδc hCnCap hδ hcchart hcfrozen hJC.2.2.1 hSel hF
    hcdF hcdc hbcCap hη hKf hKn hKnative hKe hKec
  fun hLChoice hWChoice =>
    let hn:=hNum hLChoice hWChoice
    have hRad:=actualOldNativeLiteralStationaryRadiusCurve432 step.L hL
    have hS:=hRad.2.eventually (eventually_ge_atTop (max R0 (Classical.choose (actualOldNativeLiteralT0StageSupportBudget432 step))))
    And.intro hJC.1 (And.intro hJC.2.1 (And.intro hJC.2.2.1
      (And.intro hJC.2.2.2.1 (And.intro hJC.2.2.2.2.1
        (And.intro hn (hJC.2.2.2.2.2.and hS))))))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralStationaryOwnerScalarUnion432
