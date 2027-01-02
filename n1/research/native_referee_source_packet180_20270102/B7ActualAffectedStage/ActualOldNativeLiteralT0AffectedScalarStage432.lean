import ActualOldNativeT0FineNoiseStage432
import ActualOldNativeAffectedLogStage432
import ActualOldNativeLiteralT0RectAdmission432
import ActualOldNativeAnnularOriginalLogBudget432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Filter Topology
noncomputable section
set_option maxHeartbeats 1500000
/-- Fixed original affected fine/noise and large flagged row prices, on the
same scheduled literal T0 rectangle and original scalar coupling envelope.
The exact stage L and W price thresholds are genuine before-period choices. -/
theorem actualOldNativeLiteralT0AffectedScalarStage432
    (step:ActualOrdinaryHistoryStep)(J0:ℕ)(κmin D0:ℝ)
    (r t:ℝ→ℝ)(cr Cr Ct bf bc Wth δQ Cn δc:ℝ)
    (hcr:0<cr)(hCr:0≤Cr)(hCt:0≤Ct)
    (hL:1≤step.L)(hκmin:0<κmin)(hκs:κmin≤step.κ)
    (hbf:0<bf)(hbc:0≤bc)(hW:0<Wth)(hδQ:0<δQ)(hCn:0≤Cn)(hδc:0<δc)
    (hCnCap:Cn≤actualOldT0BoxCnCap432 step.J*(step.L:ℝ))
    (hcdF:0<(actualOldNativeC3CompleteScheduledRow432 J0 step.J κmin D0).cdfine)
    (hcdc:0<(actualOldNativeC3CompleteScheduledRow432 J0 step.J κmin D0).cdout)
    (hbcCap:bc≤(actualOldNativeC3CompleteScheduledRow432 J0 step.J κmin D0).cdout/8)
    (hKf:0≤actualOldNativeScheduledMfCap432 J0 step.J κmin D0)
    (hKn:0≤actualOldNativeScheduledMnCap432 J0 step.J κmin D0)
    (hKnative:0≤actualOldNativeScheduledNCap432 J0 step.J κmin D0)
    (hKe:0≤actualOldHistUniformEllCap432 J0 κmin (actualOldNativeC3CompleteScheduledRow432 J0 step.J κmin D0))
    (hKec:0≤actualOldHistUniformEllCap432 step.J κmin (actualOldNativeScheduledOutEllRow432 J0 step.J κmin D0))
    (hr:∀ᶠ v in atTop,cr*v^2≤r v∧r v≤Cr*v^2)
    (ht:∀ᶠ v in atTop,0≤t v∧t v≤Ct*Real.exp (-v/2)*Real.exp ((Real.log v)^2)):
    let row:=actualOldNativeC3CompleteScheduledRow432 J0 step.J κmin D0
    let η:=actualOldNativeScheduledFiveRate432 J0 step.J κmin D0
    let Kf:=actualOldNativeScheduledMfCap432 J0 step.J κmin D0
    let Kn:=actualOldNativeScheduledMnCap432 J0 step.J κmin D0
    let Kc:=actualOldNativeScheduledNCap432 J0 step.J κmin D0
    let Ke:=actualOldHistUniformEllCap432 J0 κmin row
    let Kec:=actualOldHistUniformEllCap432 step.J κmin (actualOldNativeScheduledOutEllRow432 J0 step.J κmin D0)
    let Ggeo:=actualOldNativeLiftGeom432 η
    let Hgeo:=actualOldNativeLiftGeom432 (η/2)
    let Ecap:=3*(Fintype.card HistTwo:ℝ)*Ke*Ggeo
    let ECcap:=3*(Fintype.card HistTwo:ℝ)*Kec*Ggeo
    let Wcap:=3*(Fintype.card HistTwo:ℝ)*Kec*Hgeo
    let Ccap:=Real.sqrt row.cdout+Wcap
    let Cc:=2*Ccap
    let Dcap:=1+Ggeo^2*(1296*Kf^2+432*Kn^2+1728*Kc^2)
    let Kbox:=actualOldNativeLiteralT0RectBox432 step
    let kk:=4*(2/δQ)*(2*actualOldFrameBoxConstant432 Kbox Cn+4*(Kbox:ℝ))*((step.L:ℝ)^2)⁻¹
    let LfR:=kk*(6*(step.L:ℝ)^4*(2*((Kbox+2:ℕ):ℝ)+1)^4)
    let LfC:=18*kk*(2*((Kbox+2:ℕ):ℝ)+1)^4
    let BrowF:=36*Kf*(step.L:ℝ)^2*Ggeo
    let BcolF:=36*(Kf/(step.L:ℝ)^2)*Ggeo
    let BrowN:=12*Kn*Ggeo
    let BcolN:=36*Kn*Ggeo
    let CF:=Cc*(3*BcolF*(Real.sqrt row.cdfine+Ecap)+(Real.sqrt row.cdout+ECcap)*LfC)+2*bc*LfC
    let CN:=Cc*(3*BcolN*Real.sqrt step.κ+(Real.sqrt row.cdout+ECcap)*1458)+2*bc*1458
    let Caff:=row.cdout+3*Cc^2*Dcap+
        Cc*(6*BrowF*max (Real.sqrt row.cdfine) Ecap+12*Wth*BrowN*Real.sqrt step.κ+
          6*max (Real.sqrt row.cdout) ECcap*(LfR+2*Wth*4))+2*bc*(LfR+2*Wth*4)
    let Z:=18*actualOldT0BoxPriceConstant432 step.J δQ*(2*((Kbox+2:ℕ):ℝ)+1)^4
    let QB:=36*Kf*Ggeo
    let ρ:=fun v=>(4/5:ℝ)*r v
    let Tbig:=fun v=>Real.exp (-(49:ℝ)/100*v)
    (16*(Cc*(3*QB*(Real.sqrt row.cdfine+Ecap)+(Real.sqrt row.cdout+ECcap)*Z)+(row.cdout/4)*Z)≤(step.L:ℝ)*bf)→
    (8*(Cc*(3*BcolN*Real.sqrt step.κ+(Real.sqrt row.cdout+ECcap)*1458)+(row.cdout/4)*1458)≤κmin*Wth)→
    0≤kk ∧ 0≤CF ∧ 0≤CN ∧ CF≤bf/16 ∧ CN/(2*Wth)≤step.κ/16 ∧
    ∀ᶠ v in atTop,
      0≤ρ v ∧ ρ v≤r v∧((Kbox+2:ℕ):ℝ)+4≤ρ v ∧
      t v≤Tbig v ∧ 2*Wth*t v≤Tbig v ∧
      Caff*(256*(1+(ρ v+4))^4)*t v≤(bf/16)*Tbig v ∧
      Caff*(256*(1+(ρ v+4))^4)*(t v)^2≤(step.κ/16)*(Tbig v)^2 ∧
      Tbig v*(LfR+4)≤δc:=by
  intro row η Kf Kn Kc Ke Kec Ggeo Hgeo Ecap ECcap Wcap Ccap Cc Dcap Kbox kk LfR LfC BrowF BcolF BrowN BcolN CF CN Caff Z QB ρ Tbig hLChoice hWChoice
  have hG:0≤Ggeo:=by unfold Ggeo actualOldNativeLiftGeom432;positivity
  have hH:0≤Hgeo:=by unfold Hgeo actualOldNativeLiftGeom432;positivity
  have he:0≤Ecap:=by unfold Ecap;positivity
  have hec:0≤ECcap:=by unfold ECcap;positivity
  have hw:0≤Wcap:=by unfold Wcap;positivity
  have hCcap:0≤Ccap:=by unfold Ccap;positivity
  have hCc:0≤Cc:=by unfold Cc;positivity
  have hQB:0≤QB:=by unfold QB;positivity
  have hBN:0≤BcolN:=by unfold BcolN;positivity
  have hKbox:actualOldT0BoxK432 step.J=Kbox:=by
    unfold Kbox actualOldNativeLiteralT0RectBox432 actualOldT0BoxK432;omega
  have hLc:=hLChoice
  unfold Z at hLc
  rw [←hKbox] at hLc
  have hFN:=actualOldNativeT0FineNoiseStage432 step.J step.L δQ Cn QB Cc row.cdfine row.cdout bf step.κ κmin Ecap ECcap BcolN bc Wth
    hL hδQ hCn hCnCap hQB hCc hcdF.le hcdc.le hbf hκmin hκs he hec hBN hbc hbcCap hW hLc hWChoice
  have hkk:0≤kk:=by simpa only [hKbox] using hFN.1
  have hcf_eq:QB/(step.L:ℝ)^2=BcolF:=by unfold QB BcolF;ring
  have hCF:0≤CF ∧ 0≤CN ∧ CF≤bf/16 ∧ CN/(2*Wth)≤step.κ/16:=by
    simpa only [hKbox,hcf_eq] using hFN.2
  have hLfR:0≤LfR:=by unfold LfR;positivity
  have hBF:0≤BrowF:=by unfold BrowF;positivity
  have hBNr:0≤BrowN:=by unfold BrowN;positivity
  have hD:0≤Dcap:=by unfold Dcap;positivity
  have hAff:0≤Caff:=by unfold Caff;positivity
  have hκ:0<step.κ:=hκmin.trans_le hκs
  have hρ:∀ᶠ v in atTop,0≤ρ v∧ρ v≤r v:=by
    filter_upwards [hr] with v hv
    have hr0:0≤r v:=(mul_nonneg hcr.le (sq_nonneg _)).trans hv.1
    unfold ρ
    constructor <;> linarith
  have hA:=actualOldNativeAffectedLogStage432 r t ρ Cr Ct Caff Wth bf step.κ LfR δc
    hCr hCt hAff hW.le hbf hκ hLfR hδc (hr.mono fun _ hv=>hv.2) ht hρ
  have hRbox:∀ᶠ v in atTop,((Kbox+2:ℕ):ℝ)+4≤ρ v:=by
    filter_upwards [hr,eventually_ge_atTop (1:ℝ),eventually_ge_atTop ((((Kbox+2:ℕ):ℝ)+4)/((4/5:ℝ)*cr))] with v hv h1 h2
    have hh:((Kbox+2:ℕ):ℝ)+4≤((4/5:ℝ)*cr)*v:=by
      have h:= (div_le_iff₀ (show 0<(4/5:ℝ)*cr by positivity)).1 h2
      simpa only [mul_comm] using h
    have hv2:v≤v^2:=by nlinarith
    have h1:=mul_le_mul_of_nonneg_right hv2 (show 0≤(4/5:ℝ)*cr by positivity)
    have h2:=mul_le_mul_of_nonneg_right hv.1 (show 0≤(4/5:ℝ) by norm_num)
    unfold ρ
    nlinarith only [hh,h1,h2]
  refine ⟨hkk,hCF.1,hCF.2.1,hCF.2.2.1,hCF.2.2.2,?_⟩
  filter_upwards [hρ,hA,hRbox] with v hρv ha hb
  exact ⟨hρv.1,hρv.2,hb,ha.2⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralT0AffectedScalarStage432
