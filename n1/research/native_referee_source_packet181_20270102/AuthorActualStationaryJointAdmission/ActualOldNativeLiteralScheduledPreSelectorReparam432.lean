import ActualOldNativeLiteralScheduledPreSelector432
import ActualOldNativeLiteralStationaryStageEnvelope432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open MeasureTheory Filter Topology
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000

/-- The genuine before-L/then-W scheduled pre-reserve inequalities on
one stationary row record, now with the same s=log y coordinate as the
actual T0 joint physical admission. No independently selected width or
stage radius. -/
theorem actualOldNativeLiteralScheduledPreSelectorReparam432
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
          ∀ᶠ s:ℝ in atTop,
            let x:=Real.exp s-11*Real.log (L:ℝ)/(3*Real.pi^2)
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
  obtain ⟨Rsel,L0,hR,hRi,hL0,hL⟩:=actualOldNativeLiteralScheduledPreSelector432 J K steps κmin D δ bf bc
    hA hJ hK hJK hKJ hmin hκ hD hDen hδ hbf
  refine ⟨Rsel,L0,hR,hRi,hL0,fun L hLL=>?_⟩
  obtain ⟨hB,W0,hW0,hW⟩:=hL L hLL
  refine ⟨hB,W0,hW0,fun W hWW=>?_⟩
  obtain ⟨X0,hX⟩:=hW W hWW
  let ell:=11*Real.log (L:ℝ)/(3*Real.pi^2)
  let A:=max (X0+ell) 1
  have hApos:0<A:=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  filter_upwards [eventually_ge_atTop (Real.log A)] with s hs
  have ha:A≤Real.exp s:=by simpa only [Real.exp_log hApos] using Real.exp_le_exp.mpr hs
  have hx:X0≤Real.exp s-ell:=by linarith [show X0+ell≤A from le_max_left _ _]
  exact hX _ hx
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralScheduledPreSelectorReparam432
