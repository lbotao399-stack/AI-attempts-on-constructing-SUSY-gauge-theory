import ActualOldNativeLiteralStationaryOwnerNumericalStage432
import ActualOldNativeCanonicalInstalledOwnerPhysicalStage432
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
noncomputable abbrev actualOldNativeLiteralStationaryOwnerCommonCutoff432 :=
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
    (hKec:0≤actualOldHistUniformEllCap432 step.J κmin (actualOldNativeScheduledOutEllRow432 J0 step.J κmin D0))
    (m C:ℝ)(hm:0<m)(hC:0≤C) =>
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
    let ell:=11*Real.log (step.L:ℝ)/(3*Real.pi^2)
    let vv:=fun s:ℝ=>actualOldNativeLiteralStationaryRows432 step.L bf bc Rsel (Real.exp s-ell)
    let rr:=fun s:ℝ=>actualOldNativeLiteralStationaryRadius432 (Real.exp s-ell)
    let tt:=fun s:ℝ=>(vv s).t
    have hrCurve:∀ᶠ q in atTop,0≤rr q∧rr q≤(2:ℝ)*q^2:=
      hRad.1.mono fun _ hv=>⟨by linarith [hv.1],hv.2.2⟩
    have htCurve:∀ᶠ q in atTop,(1:ℝ)*Real.exp (-q/2)*Real.exp ((Real.log q)^2)≤tt q:=
      (actualOldNativeLiteralStationaryStageEnvelope432 step.L hL bf bc Rsel).mono fun _ hv=>by simpa using hv.2.1.ge
    let row:=actualOldNativeC3CompleteScheduledRow432 J0 step.J κmin D0
    let Kbox:=actualOldNativeLiteralT0RectBox432 step
    let Kflag:=max 4 (max (4*(6*(2*(Kbox+2)+1)^4)) (4*486))
    let c:=actualOldNativeOwnerCountCoefficient432 row.cdfine bf κmin row.cdout δ Wth Kflag
    have hc:0<c:=hn.2.2.2.2.2.1
    have hc0:0<c/4/2:=by positivity
    let Sanc:=actualOldNativeCanonicalOwnerStageCutoff432 step.L rr tt 2 1
      (3*C/(2*m)) ((Fintype.card (ActualOldNativeT0AxialTag432 step.L step.J):ℝ)+
        Fintype.card (ActualOldNativeT0BondTag432 step.L step.J)) (c/4/2)
      (by norm_num) (by norm_num) (by positivity) (by positivity) hc0 hrCurve htCurve
    let Rstrong:=max (200+12*((step.J+3:ℕ):ℝ)) (max R0 (Classical.choose (actualOldNativeLiteralT0StageSupportBudget432 step)))
    have hS:=hRad.2.eventually (eventually_ge_atTop Rstrong)
    let Snum:=Classical.choose (Filter.eventually_atTop.1 (hn.2.2.2.2.2.2.2.2.2))
    let Sjoint:=Classical.choose (Filter.eventually_atTop.1 (hJC.2.2.2.2.2.and hS))
    let Smax:=max Snum (max Sjoint Sanc)
    show ∃S:ℝ,∀s:ℝ,S≤s→Snum≤s∧Sjoint≤s∧Sanc≤s from
      ⟨Smax,fun s hs=>⟨(le_max_left _ _).trans hs,
        (le_max_left _ _).trans ((le_max_right _ _).trans hs),
        (le_max_right _ _).trans ((le_max_right _ _).trans hs)⟩⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralStationaryOwnerCommonCutoff432
