import ActualOldNativeAnnularOriginalLogBudget432
import ActualOldNativeOriginalWeakScalarAdmissions432
import ActualOldNativeOwnerStageCountBudget432
import ActualOldNativeLiteralT0RectAdmission432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Filter Topology
noncomputable section
set_option maxHeartbeats 2000000
/-- Same scheduled scalar choices as the literal full owner physical stage.
The original floor cutoff and actual ungauged 3/9 mismatch/defect caps jointly
pay the local reserve with count coefficient c and the annular reserve c/4.
No separately fitted error or decay parameter is selected. -/
theorem actualOldNativeLiteralT0CoupledDelayBudget432
    (step:ActualOrdinaryHistoryStep)(J0:ℕ)(κmin D0:ℝ)
    (r t tc:ℝ→ℝ)(cr Cr ct Ct bf δ Wth cchart cfrozen Cd rsel δF δQ:ℝ)
    (hcr:0<cr)(hCr:0≤Cr)(hct:0<ct)(hCt:0≤Ct)
    (hκmin:0<κmin)(hbf:0<bf)(hδ:0<δ)(hW:0<Wth)
    (hcchart:0<cchart)(hcfrozen:0<cfrozen)(hCd:0≤Cd)(hSel:0<rsel)(hF:0<δF)(hQ:0<δQ)
    (hcdF:0<(actualOldNativeC3CompleteScheduledRow432 J0 step.J κmin D0).cdfine)
    (hcdc:0<(actualOldNativeC3CompleteScheduledRow432 J0 step.J κmin D0).cdout)
    (hη:0<actualOldNativeScheduledFiveRate432 J0 step.J κmin D0)
    (hKf:0≤actualOldNativeScheduledMfCap432 J0 step.J κmin D0)
    (hKn:0≤actualOldNativeScheduledMnCap432 J0 step.J κmin D0)
    (hKnative:0≤actualOldNativeScheduledNCap432 J0 step.J κmin D0)
    (hKe:0≤actualOldHistUniformEllCap432 J0 κmin (actualOldNativeC3CompleteScheduledRow432 J0 step.J κmin D0))
    (hKec:0≤actualOldHistUniformEllCap432 step.J κmin (actualOldNativeScheduledOutEllRow432 J0 step.J κmin D0))
    (hr:∀ᶠ v in atTop,cr*v^2≤r v∧r v≤Cr*v^2)
    (ht:∀ᶠ v in atTop,ct*Real.exp (-v/2)*Real.exp ((Real.log v)^2)≤t v∧
       t v≤Ct*Real.exp (-v/2)*Real.exp ((Real.log v)^2))
    (htc:∀ᶠ v in atTop,0≤tc v∧tc v≤2*t v)
    (hMacro:∀ᶠ v in atTop,t v≤Real.exp (-(49:ℝ)/100*v)∧2*Wth*t v≤Real.exp (-(49:ℝ)/100*v)):
    let row:=actualOldNativeC3CompleteScheduledRow432 J0 step.J κmin D0
    let η:=actualOldNativeScheduledFiveRate432 J0 step.J κmin D0
    let Kf:=actualOldNativeScheduledMfCap432 J0 step.J κmin D0
    let Kn:=actualOldNativeScheduledMnCap432 J0 step.J κmin D0
    let Knative:=actualOldNativeScheduledNCap432 J0 step.J κmin D0
    let Ke:=actualOldHistUniformEllCap432 J0 κmin row
    let Kec:=actualOldHistUniformEllCap432 step.J κmin (actualOldNativeScheduledOutEllRow432 J0 step.J κmin D0)
    let Ggeo:=actualOldNativeLiftGeom432 η
    let Hgeo:=actualOldNativeLiftGeom432 (η/2)
    let Kroute:=step.L+8*actualOldNativeT0Radius432 step.L step.J
    let Kbox:=actualOldNativeLiteralT0RectBox432 step
    let Kflag:=max 4 (max (4*(6*(2*(Kbox+2)+1)^4)) (4*486))
    let c:=actualOldNativeOwnerCountCoefficient432 row.cdfine bf κmin row.cdout δ Wth Kflag
    let Ccarry:=Real.sqrt row.cdout+3*(Fintype.card HistTwo:ℝ)*Kec*Hgeo
    let CA:=max (Real.sqrt row.cdfine+actualOldNativeFineEllCap432 η Ke+36*Kf*Ggeo*Ccarry*2/(step.L:ℝ)^2)
      (2*Wth*Real.sqrt step.κ+36*Kn*Ggeo*Ccarry*2)
    let Eta0:=actualOldHistUniformContourWidth432 J0 κmin row/2
    let W0:=2*cchart+cfrozen
    let R0:=3*(Fintype.card HistTwo:ℝ)*Ke*actualOldNativeLiftGeom432 Eta0
    let V0:ℝ:=(Fintype.card (HistTwo×Fin 3):ℝ)*(Ke*(8/Eta0)*actualOldNativeLiftGeom432 (Eta0/2))*2*W0
    let EF:=max (Real.sqrt row.cdfine*(96*(2*W0)^2)) (R0*(96*(2*W0)^2)+V0)
    let Dn:ℕ:=2*(Kroute/step.L)+4
    let I:=ActualOldNativeT0Label432 step.L step.J
    let TagB:=ActualOldNativeT0BondTag432 step.L step.J
    let Mread:ℝ:=3*((2*((Fintype.card (I×I×FrameOrder)+Fintype.card (I×FrameOrder))*Kroute)+Fintype.card TagB*step.L:ℕ):ℝ)
    let Cα:=12*(2*(Dn:ℝ)+2)
    let EB:=Real.sqrt step.κ*3*((875*(Kroute:ℝ)^2+38*Kroute)*Cα^2+
      (875*(Kroute:ℝ)^2+38*Kroute)*(Cα+4*W0)^2+
      5*(Kroute:ℝ)*((6*W0)^2+2*(6*W0)*Cα)+Mread*(2*W0)*Cd*Cα)
    let CE:=max EF EB
    let Cut:=fun v=>actualOldNativeOriginalFineCut432 (r v)
    let rt:=fun v=>actualOldNativeOriginalTailCut432 step.L (r v)
    let Dball:=fun v=>actualOldNativeOriginalWeakBall432 step.L Kroute (r v)
    let Tbig:=fun v=>Real.exp (-(49:ℝ)/100*v)
    let δweak:=fun v=>actualOldNativeOriginalWeakComparisonFinalCap432 step (Dball v+1) Kroute (Tbig v)
    let E:=fun v=>actualOldNativeAnnularMismatchCap432 step row η Kf Kn Ke Kec Kroute (r v) v
    let Bdef:=fun v=>actualOldNativeAnnularDefectCap432 step η Kf Kn Knative Kroute (r v) v
    0<c ∧ 0≤Ccarry ∧ 0≤CA ∧ 0≤CE ∧
    ∀ᶠ v in atTop,
      step.L*rt v≤Cut v ∧ rt v≤Cut v/step.L ∧
      3*(Cut v/step.L)+4*(Kroute/step.L)+10≤Dball v ∧
      ((Dball v+1+3+(2*step.L+2*Kroute+4)/step.L:ℕ):ℝ)≤(4/5:ℝ)*r v ∧
      ((Dball v+1+6:ℕ):ℝ)≤(4/5:ℝ)*r v ∧
      0≤δweak v ∧ 0≤E v ∧ 0≤Bdef v ∧
      0<t v ∧ tc v≤1 ∧ t v≤Tbig v ∧ 2*Wth*t v≤Tbig v ∧
      96*(actualOldNativeLiteralT0RectSide432 step:ℝ)^10*(2*(δ*t v))<δF ∧
      3*(Kroute:ℝ)*actualOldNativeRawFineComparisonChordCap432 step Kroute (Tbig v)<1 ∧
      3*(Kroute:ℝ)*actualOldNativeRawFineComparisonChordCap432 step Kroute (Tbig v)<δF ∧
      25*(Kroute:ℝ)*δweak v<1 ∧ 3*(Kroute:ℝ)*δweak v<δF ∧
      (25*(Kroute:ℝ)*δweak v)^2/2<δQ ∧
      rsel*Real.log (2/t v)≤(step.L:ℝ)*(r v-1) ∧
      3*(actualOldNativeMColDiffCap432 step.L (step.L*rt v) (rt v) η Kf Kn (δweak v)*
        actualOldNativeE1GlobalCap432 step row η Ke (δweak v) Kroute+
        actualOldNativeMColCap432 step.L η Kf Kn*
        (actualOldNativeE1FineLocalCap432 row.cdfine η Ke (δweak v) (step.L*rt v)+
          actualOldNativeE1NoiseLocalCap432 step.κ (δweak v) Kroute)+
        actualOldNativeE1FineLocalCap432 row.cdout η Kec (δweak v) (rt v))≤E v ∧
      9*(Ggeo*Hgeo*(5184*Kf^2+1728*Kn^2+6912*Knative^2)*(2/η+2)*δweak v*step.L+
        Ggeo*Hgeo*(5184*Real.exp η*Kf^2+1728*Kn^2+6912*Knative^2)*Real.exp (-(η/2)*(rt v:ℝ)))≤Bdef v ∧
      (row.cdout*(tc v)^4/8+6*(Ccarry*tc v)*E v+3*(Ccarry*tc v)^2*Bdef v)*
         (256*(1+(2*r v+2))^4)≤c/4*(t v)^2 ∧
      actualOldNativeAnnularOwnerCountBudget432 (actualOldNativeAnnularCountConstant432 step.L)
        (r v) (t v) (tc v) (CA*t v+CE*(t v)^2) (CE*(t v)^2) (Ccarry*tc v) (E v) (Bdef v) row.cdout (c/4):=by
  intro row η Kf Kn Knative Ke Kec Ggeo Hgeo Kroute Kbox Kflag c Ccarry CA Eta0 W0 R0 V0 EF Dn I TagB Mread Cα EB CE Cut rt Dball Tbig δweak E Bdef
  have hG:0≤Ggeo:=by unfold Ggeo actualOldNativeLiftGeom432;positivity
  have hH:0≤Hgeo:=by unfold Hgeo actualOldNativeLiftGeom432;positivity
  have hCarry:0≤Ccarry:=by
    unfold Ccarry
    exact add_nonneg (Real.sqrt_nonneg _) (by positivity)
  have hCA:0≤CA:=by
    apply le_trans (show 0≤2*Wth*Real.sqrt step.κ+36*Kn*Ggeo*Ccarry*2 by positivity)
    exact le_max_right _ _
  have hCE:0≤CE:=by
    apply le_trans (show 0≤Real.sqrt row.cdfine*(96*(2*W0)^2) by positivity)
    exact (le_max_left _ _).trans (le_max_left _ _)
  have hc:0<c:=by
    unfold c actualOldNativeOwnerCountCoefficient432
    exact div_pos (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))) (by positivity)
  refine ⟨hc,hCarry,hCA,hCE,?_⟩
  have hFloor:=actualOldNativeOriginalCutoffSchedule432 step.L Kroute step.hL r cr Cr hcr hCr hr
  let CD:ℝ:=3*Cr/100000+(4*(Kroute/step.L)+10:ℕ)
  let ctail:=cr/(200000*(step.L:ℝ))
  have hCD:0≤CD:=hFloor.1
  have hctail:0<ctail:=hFloor.2.1
  have hrt:∀ᶠ v in atTop,ctail*v^2≤(rt v:ℝ):=hFloor.2.2.mono fun _ hv=>hv.2.2.1
  have hD:∀ᶠ v in atTop,(Dball v:ℝ)≤CD*v^2:=hFloor.2.2.mono fun _ hv=>hv.2.2.2.1
  have hrv:∀ᶠ v in atTop,0≤r v∧r v≤Cr*v^2:=hr.mono fun _ hv=>⟨(mul_nonneg hcr.le (sq_nonneg _)).trans hv.1,hv.2⟩
  have hDelayed:=actualOldNativeDelayedActualStage432 step row η Kf Kn Ke Kec Kroute rt Dball r t tc
    ctail Cr CD ct Ct Ccarry c hctail hCr hCD hct hCt hη hKf hKn hKe hKec hcdc.le hCarry hc hrv hrt hD ht htc Knative hKnative
  have hAnn:=actualOldNativeAnnularOriginalLogBudget432 step row η Kf Kn Ke Kec Knative Kroute r t tc
    cr Cr ct Ct CA CE Ccarry (c/4) hcr hCr hct hCt hη hCA hCE hCarry (by positivity) hcdc.le hr ht htc
  obtain ⟨Cδ,hCδ,hδEnv⟩:=actualOldNativeDelayedWeakRadiusScale432 step Kroute Dball CD hCD hD
  have hBand:=actualOldNativeDelayedComparableBand432 t ct Ct hct hCt ht
  have hWeak:=actualOldNativeOriginalWeakScalarAdmissions432 step.L Kroute (actualOldNativeLiteralT0RectSide432 step) step.hL
    r t tc δweak cr rsel δ δF δQ Cδ hcr hSel hδ.le hF hQ hCδ (hr.mono fun _ hv=>hv.1)
    (by filter_upwards [hBand,hMacro] with v h1 h2;exact ⟨h1.1,h2.1⟩) htc hδEnv
  filter_upwards [hFloor.2.2,hDelayed,hAnn,hδEnv,hWeak,hMacro] with v hfloor hd ha hδv hw hm
  obtain ⟨hE0,hB0,hEw,hBw,hDelay⟩:=hd
  obtain ⟨hE1,hB1,hbudget⟩:=ha
  obtain ⟨htp,htcs,hsmallF,hsmallRaw,hpassRaw,_,_,hsmall,hpassF,hpassQ,hsel⟩:=hw
  refine ⟨hfloor.1,hfloor.2.1,hfloor.2.2.2.2.1,hfloor.2.2.2.2.2.1,hfloor.2.2.2.2.2.2,
    hδv.1,hE0,hB0,htp,htcs,hm.1,hm.2,hsmallF,hsmallRaw,hpassRaw,hsmall,hpassF,hpassQ,hsel,hEw,?_,hDelay,hbudget⟩
  calc
    _=9*((Ggeo*Hgeo*(5184*Kf^2+1728*Kn^2+6912*Knative^2)*(2/η+2)*(step.L:ℝ))*δweak v+
        Ggeo*Hgeo*(5184*Real.exp η*Kf^2+1728*Kn^2+6912*Knative^2)*Real.exp (-(η/2)*(rt v:ℝ))) := by ring
    _≤Bdef v:=hBw
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralT0CoupledDelayBudget432
