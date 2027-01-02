import ActualOldNativeLiteralOwnerScalarPrices432
import ActualOldNativeLiteralStationaryRadiusCurve432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Filter Topology
noncomputable section
set_option maxHeartbeats 2000000
set_option quotPrecheck false
set_option maxRecDepth 4096
/-- Joint original scalar stage at exactly s=log y, x=exp s-ell.
The same literal actual stationary record drives BOTH affected/flag price
and delayed local/annular price; no independent r,t,tc or macro envelope.
The before-period L/W thresholds are the original explicit scalar admissions. -/
noncomputable abbrev actualOldNativeLiteralStationaryOwnerNumericalRecord432 :=
  fun (step:ActualOrdinaryHistoryStep)(J0:ℕ)(κmin D0:ℝ)
    (bf bc Rsel Wth δQ Cn δc δ cchart cfrozen Cd δF:ℝ)
    (hL:1≤step.L)(hκmin:0<κmin)(hκs:κmin≤step.κ)
    (hbf:0<bf)(hbc:0≤bc)(hW:0<Wth)(hδQ:0<δQ)(hCn:0≤Cn)(hδc:0<δc)
    (hCnCap:Cn≤actualOldT0BoxCnCap432 step.J*(step.L:ℝ))
    (hδ:0<δ)(hcchart:0<cchart)(hcfrozen:0<cfrozen)(hCd:0≤Cd)(hSel:0<Rsel)(hF:0<δF)
    (hcdF:0<(actualOldNativeC3CompleteScheduledRow432 J0 step.J κmin D0).cdfine)
    (hcdc:0<(actualOldNativeC3CompleteScheduledRow432 J0 step.J κmin D0).cdout)
    (hbcCap:bc≤(actualOldNativeC3CompleteScheduledRow432 J0 step.J κmin D0).cdout/8)
    (hη:0<actualOldNativeScheduledFiveRate432 J0 step.J κmin D0)
    (hKf:0≤actualOldNativeScheduledMfCap432 J0 step.J κmin D0)
    (hKn:0≤actualOldNativeScheduledMnCap432 J0 step.J κmin D0)
    (hKnative:0≤actualOldNativeScheduledNCap432 J0 step.J κmin D0)
    (hKe:0≤actualOldHistUniformEllCap432 J0 κmin (actualOldNativeC3CompleteScheduledRow432 J0 step.J κmin D0))
    (hKec:0≤actualOldHistUniformEllCap432 step.J κmin (actualOldNativeScheduledOutEllRow432 J0 step.J κmin D0)) =>
  let ell:=11*Real.log (step.L:ℝ)/(3*Real.pi^2)
  let vv:=fun s:ℝ=>actualOldNativeLiteralStationaryRows432 step.L bf bc Rsel (Real.exp s-ell)
  let rr:=fun s:ℝ=>actualOldNativeLiteralStationaryRadius432 (Real.exp s-ell)
  fun hLChoice hWChoice (s:ℝ)(v:ActualPhysicalRowScalars)(r:ℝ)(cut:ℕ)
      (hVEq:v=vv s)(hrEq:r=rr s)(hCutEq:cut=actualOldNativeOriginalFineCut432 r) hNumCut =>
    let hNAt:=actualOldNativeLiteralStationaryOwnerNumericalAt432 step J0 κmin D0 bf bc Rsel Wth δQ Cn δc δ cchart cfrozen Cd δF
      hL hκmin hκs hbf hbc hW hδQ hCn hδc hCnCap hδ hcchart hcfrozen hCd hSel hF
      hcdF hcdc hbcCap hη hKf hKn hKnative hKe hKec hLChoice hWChoice s v r cut hVEq hrEq hCutEq hNumCut
    let hN:=hNAt.1
    let hAt:=hNAt.2.1
    let ha:=hAt.1
    let hc:=hAt.2.1
    let henv:=hAt.2.2
    have hVbf:v.bf=bf:=hNAt.2.2.1
    have hVbc:v.bc=bc:=hNAt.2.2.2.1
    have hVsel:v.rsel=Rsel:=hNAt.2.2.2.2.1
    show ActualOldNativeLiteralOwnerScalarPrices432 step J0 κmin D0 v r cut s δF δQ Cn δc δ Wth cchart cfrozen Cd from by
      exact ⟨hN.1,
        (by simpa only [hVbf,hVbc,hVsel] using hN.2.2.2.1),
        (by simpa only [hVbf,hVbc,hVsel] using hN.2.2.2.2.1),
        (by simpa only [hVbf,hVbc,hVsel] using div_pos hN.2.2.2.2.2.1 (by norm_num)),
        ha.1,
        ha.2.1,
        ha.2.2.1,
        ha.2.2.2.1,
        ha.2.2.2.2.1,
        (by simpa only [hVbf,hVbc,hVsel] using ha.2.2.2.2.2.1),
        (by simpa only [hVbf,hVbc,hVsel] using ha.2.2.2.2.2.2.1),
        ha.2.2.2.2.2.2.2,
        hc.1,
        hc.2.1,
        hc.2.2.1,
        hc.2.2.2.1,
        hc.2.2.2.2.1,
        hc.2.2.2.2.2.1,
        hc.2.2.2.2.2.2.1,
        hc.2.2.2.2.2.2.2.1,
        hc.2.2.2.2.2.2.2.2.1,
        henv.2.2.2.1.le,
        henv.2.2.2.2.1,
        hc.2.2.2.2.2.2.2.2.2.1,
        henv.2.2.2.2.2,
        hc.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        (by simpa only [hVbf,hVbc,hVsel] using hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
        hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        (by simpa only [hVbf,hVbc,hVsel] using hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
        (mul_nonneg hN.2.2.2.2.2.2.2.2.1 (sq_nonneg _)),
        (mul_nonneg hN.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.1.le),
        (mul_nonneg hN.2.2.2.2.2.2.1 henv.2.2.2.1.le),
        (by simpa only [hVbf,hVbc,hVsel] using hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralStationaryOwnerNumericalRecord432
