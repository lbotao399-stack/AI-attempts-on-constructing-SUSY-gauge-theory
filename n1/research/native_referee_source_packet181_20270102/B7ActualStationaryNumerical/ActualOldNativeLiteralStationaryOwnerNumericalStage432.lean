import ActualOldNativeLiteralT0AffectedScalarStage432
import ActualOldNativeLiteralT0CoupledDelayBudget432
import ActualOldNativeLiteralStationaryRadiusCurve432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Filter Topology
noncomputable section
set_option maxHeartbeats 1500000
/-- Joint original scalar stage at exactly s=log y, x=exp s-ell.
The same literal actual stationary record drives BOTH affected/flag price
and delayed local/annular price; no independent r,t,tc or macro envelope.
The before-period L/W thresholds are the original explicit scalar admissions. -/
noncomputable abbrev actualOldNativeLiteralStationaryOwnerNumericalStage432 :=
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
  let r:=fun s:ℝ=>actualOldNativeLiteralStationaryRadius432 (Real.exp s-ell)
  let t:=fun s:ℝ=>(vv s).t
  let tc:=fun s:ℝ=>(vv s).tc
  have hEnv:=actualOldNativeLiteralStationaryStageEnvelope432 step.L hL bf bc Rsel
  have hRad:=actualOldNativeLiteralStationaryRadiusCurve432 step.L hL
  have hr:∀ᶠ s in atTop,(1/4:ℝ)*s^2≤r s∧r s≤2*s^2:=by
    filter_upwards [hRad.1,eventually_ge_atTop (2:ℝ)] with s hs h2
    exact ⟨by nlinarith only [hs.2.1,mul_nonneg (sub_nonneg.mpr h2) (show 0≤3*s-2 by linarith)],hs.2.2⟩
  have ht:∀ᶠ s in atTop,(1:ℝ)*Real.exp (-s/2)*Real.exp ((Real.log s)^2)≤t s∧
    t s≤(1:ℝ)*Real.exp (-s/2)*Real.exp ((Real.log s)^2):=by
    filter_upwards [hEnv] with s hs
    exact ⟨by simpa using hs.2.1.ge,by simpa using hs.2.1.le⟩
  have ht0:∀ᶠ s in atTop,0≤t s∧t s≤(1:ℝ)*Real.exp (-s/2)*Real.exp ((Real.log s)^2):=by
    filter_upwards [hEnv,ht] with s hs hts
    exact ⟨hs.2.2.1.le,hts.2⟩
  have htc:∀ᶠ s in atTop,0≤tc s∧tc s≤2*t s:=by
    filter_upwards [hEnv] with s hs
    exact ⟨hs.2.2.2.1.le,hs.2.2.2.2.1⟩
  let hAff:=actualOldNativeLiteralT0AffectedScalarStage432 step J0 κmin D0 r t (1/4) 2 1 bf bc Wth δQ Cn δc
    (by norm_num) (by norm_num) (by norm_num) hL hκmin hκs hbf hbc hW hδQ hCn hδc hCnCap hcdF hcdc hbcCap hKf hKn hKnative hKe hKec hr ht0
  fun hLChoice hWChoice =>
    let ha:=hAff hLChoice hWChoice
    have hMacro:∀ᶠ s in atTop,t s≤Real.exp (-(49:ℝ)/100*s)∧2*Wth*t s≤Real.exp (-(49:ℝ)/100*s):=
      ha.2.2.2.2.2.mono fun _ hs=>⟨hs.2.2.2.1,hs.2.2.2.2.1⟩
    let hc:=actualOldNativeLiteralT0CoupledDelayBudget432 step J0 κmin D0 r t tc (1/4) 2 1 1 bf δ Wth cchart cfrozen Cd Rsel δF δQ
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hκmin hbf hδ hW hcchart hcfrozen hCd hSel hF hδQ
      hcdF hcdc hη hKf hKn hKnative hKe hKec hr ht htc hMacro
    And.intro ha.1 (And.intro ha.2.1 (And.intro ha.2.2.1 (And.intro ha.2.2.2.1 (And.intro ha.2.2.2.2.1
      (And.intro hc.1 (And.intro hc.2.1 (And.intro hc.2.2.1 (And.intro hc.2.2.2.1
        (ha.2.2.2.2.2.and (hc.2.2.2.2.and hEnv))))))))))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralStationaryOwnerNumericalStage432
