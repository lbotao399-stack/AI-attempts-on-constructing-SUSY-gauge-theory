import ActualOldNativeOriginalWeakScalarAdmissions432
import ActualOldNativeOriginalCutoffFloorSchedule432
import ActualOldNativeDelayedActualStage432
import ActualOldNativeAffectedLogStage432
namespace Step17Source.Occupied.Marked
open Filter Topology Step17Source.Occupied.HardTwo
noncomputable section
set_option maxHeartbeats 800000

/-- Same original v=log(gbar^-2), comparable threshold and physical
fixed-stage cut. No fitted weak delta or selector radius. -/
theorem actualOldNativeOriginalWeakStageAdmissions432
    (step:ActualOrdinaryHistoryStep)(K p:ℕ)(r t tc:ℝ→ℝ)
    (cr Cr ct Ct s δf δF δQ:ℝ)
    (hc:0<cr)(hCr:0≤Cr)(hct:0<ct)(hCt:0≤Ct)(hs:0<s)(hδf:0≤δf)(hF:0<δF)(hQ:0<δQ)
    (hr:∀ᶠ v in atTop,cr*v^2≤r v∧r v≤Cr*v^2)
    (ht:∀ᶠ v in atTop,ct*Real.exp (-v/2)*Real.exp ((Real.log v)^2)≤t v∧
      t v≤Ct*Real.exp (-v/2)*Real.exp ((Real.log v)^2))
    (htc:∀ᶠ v in atTop,0≤tc v∧tc v≤2*t v):
    let Dball:=fun v=>actualOldNativeOriginalWeakBall432 step.L K (r v)
    let e:=fun v=>actualOldNativeOriginalWeakComparisonFinalCap432 step (Dball v+1) K (Real.exp (-(49:ℝ)/100*v))
    ∀ᶠ v in atTop,
      let A:=Real.exp (-(49:ℝ)/100*v)
      0<t v ∧ tc v≤1 ∧
      96*(p:ℝ)^10*(2*(δf*t v))<δF ∧
      3*(K:ℝ)*actualOldNativeRawFineComparisonChordCap432 step K A<1 ∧
      3*(K:ℝ)*actualOldNativeRawFineComparisonChordCap432 step K A<δF ∧
      3*(K:ℝ)*actualOldNativeRawFineComparisonChordCap432 step K (t v)<1 ∧
      3*(K:ℝ)*actualOldNativeRawFineComparisonChordCap432 step K (t v)<δF ∧
      25*(K:ℝ)*e v<1 ∧ 3*(K:ℝ)*e v<δF ∧
      (25*(K:ℝ)*e v)^2/2<δQ ∧
      s*Real.log (2/t v)≤(step.L:ℝ)*(r v-1):=by
  intro Dball e
  have hfloor:=actualOldNativeOriginalCutoffSchedule432 step.L K step.hL r cr Cr hc hCr hr
  let CD:ℝ:=3*Cr/100000+(4*(K/step.L)+10:ℕ)
  have hCD:0≤CD:=hfloor.1
  have hD:∀ᶠ v in atTop,(Dball v:ℝ)≤CD*v^2:=hfloor.2.2.mono fun _ hv=>hv.2.2.2.1
  obtain ⟨Ce,hCe,he⟩:=actualOldNativeDelayedWeakRadiusScale432 step K Dball CD hCD hD
  have hb:=actualOldNativeDelayedComparableBand432 t ct Ct hct hCt ht
  have hr0:∀ᶠ v in atTop,0≤(0:ℝ)∧0≤r v:=hr.mono fun v hv=>⟨le_rfl,(mul_nonneg hc.le (sq_nonneg _)).trans hv.1⟩
  have hu:=actualOldNativeAffectedLogStage432 r t (fun _=>0) Cr Ct 0 0 1 1 0 1 hCr hCt
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (hr.mono fun _ hv=>hv.2) (hb.mono fun _ hv=>hv.2) hr0
  have htA:∀ᶠ v in atTop,Real.exp (-v/2)≤t v∧t v≤Real.exp (-(49:ℝ)/100*v):=by
    filter_upwards [hb,hu] with v hv hu
    exact ⟨hv.1,hu.2.1⟩
  simpa only [actualOldNativeRawFineComparisonChordCap432] using
    actualOldNativeOriginalWeakScalarAdmissions432 step.L K p step.hL r t tc e cr s δf δF δQ Ce
      hc hs hδf hF hQ hCe (hr.mono fun _ hv=>hv.1) htA htc he
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOriginalWeakStageAdmissions432
