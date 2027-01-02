import ActualOldNativeLiteralScheduledPreChoice432
import ActualOldNativeLiteralStationaryWidths432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open MeasureTheory
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000

/-- Choose the real original scheduled row/selector before the block: the
incoming and outgoing fixed history indices determine the literal
five contour rate/row constants. Then choose L, then W, then x.
The supplied inequalities are the exact pre-reserve operands of the
physical stage caller, on the actual stationary row scalars. -/
theorem actualOldNativeLiteralScheduledPreSelector432
    (J K:ℕ)(steps:List ActualOrdinaryHistoryStep)(κmin D δ bf bc:ℝ)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)(hK:4≤K)
    (hJK:K≤J)(hKJ:J≤K+1)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hD:0≤D)
    (hDen:∀ε:ℤ,ε=1 ∨ ε= -1→∀a:Fin 4,∀p:HistMomentum,‖p‖≤6→
      ‖(((ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p a))))⁻¹‖≤D)
    (hδ:0<δ)(hbf:0<bf):
    let row:=actualOldNativeC3CompleteScheduledRow432 J K κmin D
    let η:=actualOldNativeScheduledFiveRate432 J K κmin D
    let Kf:=actualOldNativeScheduledMfCap432 J K κmin D
    let Kn:=actualOldNativeScheduledMnCap432 J K κmin D
    let Ke:=actualOldHistUniformEllCap432 J κmin row
    let Kec:=actualOldHistUniformEllCap432 K κmin (actualOldNativeScheduledOutEllRow432 J K κmin D)
    let G:=actualOldNativeLiftGeom432 η
    let H:=actualOldNativeLiftGeom432 (η/2)
    let Ecap:=3*(Fintype.card HistTwo:ℝ)*Ke*G
    let Ccap:=Real.sqrt row.cdout+3*(Fintype.card HistTwo:ℝ)*Kec*H
    ∃Rsel L0:ℝ,0<Rsel∧Rsel⁻¹≤η/2∧1≤L0∧
      ∀L:ℕ,L0≤(L:ℝ)→
        actualOldNativeC3BlockSquareThreshold432 J κmin D≤(L:ℝ)^2∧
        ∃W0:ℝ,0<W0∧∀W:ℝ,W0≤W→
          ∃X0:ℝ,∀x:ℝ,X0≤x→
            let v:=actualOldNativeLiteralStationaryRows432 L bf bc Rsel x
            let r:=actualOldNativeLiteralStationaryRadius432 x
            0<v.t∧0<v.tc∧v.tc≤2*v.t∧(1/2:ℝ)≤v.tc/v.t∧
            0<v.rsel∧v.rsel⁻¹≤η/2∧
            v.rsel*Real.log (2/v.t)≤(L:ℝ)*(r-1)∧
            24*(36*Kf*G)*Ccap≤(L:ℝ)^2*(Real.sqrt row.cdfine*δ)∧
            12*(36*Kf*G)*Ccap*Real.sqrt row.cdfine≤(L:ℝ)^2*v.bf∧
            24*(36*Kf*G)*Ccap*Ecap*(256*256*(max 1 v.rsel)^4+1)≤(L:ℝ)^2*v.bf∧
            24*(36*Kn*G)*Ccap≤Real.sqrt κmin*W:=by
  intro row η Kf Kn Ke Kec G H Ecap Ccap
  have hprice:=actualOldNativeScheduledBeforeLScalarPrices432 J K steps κmin D hA hJ hK hJK hKJ hmin hκ hD hDen
  obtain ⟨Rsel,hR,hRi,L0,hL0,hL⟩:=actualOldNativeLiteralScheduledPreChoice432 J K κmin D δ bf hmin hδ hbf
    hprice.1 hprice.2.1
  refine ⟨Rsel,L0,hR,hRi,hL0,fun L hL0L=>?_⟩
  have hh:=hL L hL0L
  refine ⟨hh.2.1,?_⟩
  obtain ⟨W0,hW0,hW⟩:=hh.2.2
  refine ⟨W0,hW0,fun W hWb=>?_⟩
  have hLn:1≤L:=by exact_mod_cast hL0.trans hL0L
  obtain ⟨Xcut,hX⟩:=actualOldNativeLiteralSelectorSchedule432 (L:ℝ) Rsel (hL0.trans hL0L) hR.le
  obtain ⟨Xratio,hRatio⟩:=actualOldNativeLiteralStationaryWidthsComparable432 L hLn
  refine ⟨max Xcut Xratio,fun x hx=>?_⟩
  let v:=actualOldNativeLiteralStationaryRows432 L bf bc Rsel x
  have hs:=hX x ((le_max_left _ _).trans hx)
  have hrat:=hRatio x ((le_max_right _ _).trans hx)
  have hp:=hh.1 v le_rfl rfl
  exact ⟨hs.1,hrat.2.1,hrat.2.2.1,hrat.2.2.2.1,hR,hRi,hs.2,hp.1,hp.2.1,hp.2.2,hW W hWb⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralScheduledPreSelector432
