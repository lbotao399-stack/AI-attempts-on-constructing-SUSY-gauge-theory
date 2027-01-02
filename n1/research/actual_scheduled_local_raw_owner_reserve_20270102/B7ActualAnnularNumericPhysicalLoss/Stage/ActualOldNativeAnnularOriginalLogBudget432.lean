import ActualOldNativeAnnularDelayScale432
import ActualOldNativeAnnularTaylorLimits432
import ActualOldNativeOriginalCutoffFloorSchedule432
namespace Step17Source.Occupied.Marked
open Filter Topology Step17Source.Occupied.HardTwo
noncomputable section
set_option maxHeartbeats 1000000

/-- Fixed common cardinal price for the true per-owner H200 annular
fine, noise, and coarse row masks, before choosing coupling. -/
def actualOldNativeAnnularCountConstant432(L:ℕ):ℝ:=
  max (6*(L:ℝ)^4*405^4) (256*203^4)

/-- An exact numeric receiver, universal over all finite count rosters.
An actual H200 source client will supply the three literal counts. -/
def actualOldNativeAnnularOwnerCountBudget432(C r t tc A E V Dm Dg cdc c:ℝ):Prop:=
  ∀NF NB NC nseed:ℝ,0≤NF→0≤NB→0≤NC→0≤nseed→
    NF≤C*(1+r)^4*nseed→NB≤C*(1+r)^4*nseed→NC≤C*(1+r)^4*nseed→
    6*A*E*NF+3*A*E*NB+(cdc*tc^4/8+6*V*Dm+3*V^2*Dg)*NC≤c*t^2*nseed/4

theorem actualOldNativeAnnularCountLog432(C Cr r v:ℝ)(hC:0≤C)(hCr:0≤Cr)
    (hr:0≤r)(hvr:r≤Cr*v^2)(hv:1≤v):
    C*(1+r)^4≤(C*(1+Cr)^4)*v^8:=by
  have hv2:1≤v^2:=by nlinarith
  have h1:1+r≤(1+Cr)*v^2:=by nlinarith
  calc
    _≤C*((1+Cr)*v^2)^4:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h1 4) hC
    _=_:=by ring

/-- The actual literal original delay envelopes from 3/9 raw row prices,
at the same floor cutoff and weak FinalCap. These definitions only
upper bound the raw mismatch/defect; no additional fit. -/
def actualOldNativeAnnularMismatchCap432
    (step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (η Kf Kn Ke Kc:ℝ)(K:ℕ)(r v:ℝ):ℝ:=
  let rt:=actualOldNativeOriginalTailCut432 step.L r
  let Dball:=actualOldNativeOriginalWeakBall432 step.L K r
  let δ:=actualOldNativeOriginalWeakComparisonFinalCap432 step (Dball+1) K (Real.exp (-(49:ℝ)/100*v))
  let CE:=max 0 (max (actualOldNativeWeakMismatchQuadConstant432 step row η Kf Kn Ke Kc K)
    (actualOldNativeWeakMismatchTailConstant432 step row η Kf Kn Ke Kc K))
  CE*(δ^2+δ*Real.exp (-(η/2)*(rt:ℝ)))

def actualOldNativeAnnularDefectCap432
    (step:ActualOrdinaryHistoryStep)(η Kf Kn Knative:ℝ)(K:ℕ)(r v:ℝ):ℝ:=
  let rt:=actualOldNativeOriginalTailCut432 step.L r
  let Dball:=actualOldNativeOriginalWeakBall432 step.L K r
  let δ:=actualOldNativeOriginalWeakComparisonFinalCap432 step (Dball+1) K (Real.exp (-(49:ℝ)/100*v))
  let G:=actualOldNativeLiftGeom432 η*actualOldNativeLiftGeom432 (η/2)
  let DA:=G*(5184*Kf^2+1728*Kn^2+6912*Knative^2)*(2/η+2)*(step.L:ℝ)
  let DB:=G*(5184*Real.exp η*Kf^2+1728*Kn^2+6912*Knative^2)
  9*(max 0 (max DA DB))*(δ+Real.exp (-(η/2)*(rt:ℝ)))

/-- All original annular scalar prices at one common fixed stage,
before all admitted radii/periods. Actual Taylor functions are the
literal O(t), O(t²) price from the registered local residual source.
The coarse terms are the same actual weak raw envelopes and the
same physical tc carry. No assumed limit of their products. -/
theorem actualOldNativeAnnularOriginalLogBudget432
    (step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (η Kf Kn Ke Kc Knative:ℝ)(K:ℕ)(r t tc:ℝ→ℝ)
    (cr Cr ct Ct CA CE Ccarry c:ℝ)
    (hcr:0<cr)(hCr:0≤Cr)(hct:0<ct)(hCt:0≤Ct)(hη:0<η)
    (hCA:0≤CA)(hCE:0≤CE)(hcarry:0≤Ccarry)(hc:0<c)(hcdc:0≤row.cdout)
    (hr:∀ᶠ v in atTop,cr*v^2≤r v∧r v≤Cr*v^2)
    (ht:∀ᶠ v in atTop,ct*Real.exp (-v/2)*Real.exp ((Real.log v)^2)≤t v∧
      t v≤Ct*Real.exp (-v/2)*Real.exp ((Real.log v)^2))
    (htc:∀ᶠ v in atTop,0≤tc v∧tc v≤2*t v):
    let A:=fun v=>CA*t v+CE*(t v)^2
    let E:=fun v=>CE*(t v)^2
    let V:=fun v=>Ccarry*tc v
    let Dm:=fun v=>actualOldNativeAnnularMismatchCap432 step row η Kf Kn Ke Kc K (r v) v
    let Dg:=fun v=>actualOldNativeAnnularDefectCap432 step η Kf Kn Knative K (r v) v
    ∀ᶠ v in atTop,0≤Dm v∧0≤Dg v∧
      actualOldNativeAnnularOwnerCountBudget432 (actualOldNativeAnnularCountConstant432 step.L)
        (r v) (t v) (tc v) (A v) (E v) (V v) (Dm v) (Dg v) row.cdout c:=by
  intro A E V Dm Dg
  let rt:=fun v=>actualOldNativeOriginalTailCut432 step.L (r v)
  let Dball:=fun v=>actualOldNativeOriginalWeakBall432 step.L K (r v)
  let δ:=fun v=>actualOldNativeOriginalWeakComparisonFinalCap432 step (Dball v+1) K (Real.exp (-(49:ℝ)/100*v))
  let CEw:=max 0 (max (actualOldNativeWeakMismatchQuadConstant432 step row η Kf Kn Ke Kc K)
    (actualOldNativeWeakMismatchTailConstant432 step row η Kf Kn Ke Kc K))
  let G:=actualOldNativeLiftGeom432 η*actualOldNativeLiftGeom432 (η/2)
  let DA:=G*(5184*Kf^2+1728*Kn^2+6912*Knative^2)*(2/η+2)*(step.L:ℝ)
  let DB:=G*(5184*Real.exp η*Kf^2+1728*Kn^2+6912*Knative^2)
  let CBw:=9*max 0 (max DA DB)
  let Ccard:=actualOldNativeAnnularCountConstant432 step.L
  let Clog:=Ccard*(1+Cr)^4
  have hCcard:0≤Ccard:=by unfold Ccard actualOldNativeAnnularCountConstant432;positivity
  have hClog:0≤Clog:=by unfold Clog;positivity
  have hCEw:0≤CEw:=le_max_left _ _
  have hCBw:0≤CBw:=mul_nonneg (by norm_num) (le_max_left _ _)
  have hfloor:=actualOldNativeOriginalCutoffSchedule432 step.L K step.hL r cr Cr hcr hCr hr
  let CD:ℝ:=3*Cr/100000+(4*(K/step.L)+10:ℕ)
  let ctail:=cr/(200000*(step.L:ℝ))
  have hCD:0≤CD:=hfloor.1
  have hctail:0<ctail:=hfloor.2.1
  have hrt:∀ᶠ v in atTop,ctail*v^2≤(rt v:ℝ):=hfloor.2.2.mono fun _ hv=>hv.2.2.1
  have hD:∀ᶠ v in atTop,(Dball v:ℝ)≤CD*v^2:=hfloor.2.2.mono fun _ hv=>hv.2.2.2.1
  have hband:=actualOldNativeDelayedComparableBand432 t ct Ct hct hCt ht
  obtain ⟨Cδ,hCδ,hδ⟩:=actualOldNativeDelayedWeakRadiusScale432 step K Dball CD hCD hD
  have hDm:∀ᶠ v in atTop,0≤Dm v∧Dm v≤CEw*((δ v)^2+δ v*Real.exp (-(η/2)*(rt v:ℝ))):=by
    filter_upwards [hδ] with v hv
    exact ⟨mul_nonneg hCEw (add_nonneg (sq_nonneg _) (mul_nonneg hv.1 (Real.exp_nonneg _))),le_rfl⟩
  have hDg:∀ᶠ v in atTop,0≤Dg v∧Dg v≤CBw*(δ v+Real.exp (-(η/2)*(rt v:ℝ))):=by
    filter_upwards [hδ] with v hv
    exact ⟨mul_nonneg hCBw (add_nonneg hv.1 (Real.exp_nonneg _)),le_rfl⟩
  obtain ⟨hMlim,hGlim⟩:=actualOldNativeDelayedWeakScaleBudgets432
    (fun v=>(rt v:ℝ)) t δ Dm Dg ctail η Cδ CEw CBw hctail hη hCδ hCEw hCBw hrt
      (hband.mono fun _ hv=>hv.1) hδ hDm hDg
  have hT8:=actualOldNativeAnnularTLimit432 t Ct hCt (hband.mono fun _ hv=>hv.2)
  have hT2:=actualOldNativeDelayedTScale432 t Ct hCt (hband.mono fun _ hv=>hv.2)
  have htp:∀ᶠ v in atTop,0<t v:=hband.mono fun _ hv=>(Real.exp_pos _).trans_le hv.1
  have ht1:∀ᶠ v in atTop,0<t v∧t v≤1:=by
    filter_upwards [htp,hT8.eventually (gt_mem_nhds (by norm_num:(0:ℝ)<1)),eventually_ge_atTop (1:ℝ)] with v hv h8 hv1
    have hh:1≤v^8:=by simpa using pow_le_pow_left₀ (by norm_num:(0:ℝ)≤1) hv1 8
    exact ⟨hv,(by nlinarith only [mul_le_mul_of_nonneg_right hh hv.le,h8])⟩
  have hA:∀ᶠ v in atTop,0≤A v∧A v≤CA*t v+E v:=htp.mono fun _ hv=>⟨by dsimp [A];positivity,le_rfl⟩
  have hE:∀ᶠ v in atTop,0≤E v∧E v≤CE*(t v)^2:=Filter.Eventually.of_forall fun _=>⟨by dsimp [E];positivity,le_rfl⟩
  have hV:∀ᶠ v in atTop,0≤V v∧V v≤Ccarry*tc v:=htc.mono fun _ hv=>⟨mul_nonneg hcarry hv.1,le_rfl⟩
  have hF:=actualOldNativeAnnularTaylorProductLimit432 t A E CA CE hCA hCE ht1 hA hE hT8
  have hCoarse:=actualOldNativeAnnularCoarsePriceLimit432 t tc V Dm Dg row.cdout Ccarry hcdc hcarry htp htc hV
    (hDm.mono fun _ hv=>hv.1) (hDg.mono fun _ hv=>hv.1) hT2 hMlim hGlim
  have hPrice:=actualOldNativeAnnularDelayScale432 t tc A E V Dm Dg Clog Clog Clog row.cdout c
    hClog hClog hClog hcdc hc htp (hA.mono fun _ hv=>hv.1) (hE.mono fun _ hv=>hv.1)
    (hV.mono fun _ hv=>hv.1) (hDm.mono fun _ hv=>hv.1) (hDg.mono fun _ hv=>hv.1) hF hCoarse
  filter_upwards [hPrice,hDm,hDg,hr,eventually_ge_atTop (1:ℝ)] with v hv hmv hgv hrv hv1
  refine ⟨hmv.1,hgv.1,?_⟩
  intro NF NB NC ns hNF hNB hNC hns hfc hbc hcc
  have hr0:0≤r v:=(mul_nonneg hcr.le (sq_nonneg v)).trans hrv.1
  have hlog:=actualOldNativeAnnularCountLog432 Ccard Cr (r v) v hCcard hCr hr0 hrv.2 hv1
  have hh:=mul_le_mul_of_nonneg_right hlog hns
  exact hv NF NB NC ns hNF hNB hNC hns (hfc.trans hh) (hbc.trans hh) (hcc.trans hh)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularCountLog432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularOriginalLogBudget432
