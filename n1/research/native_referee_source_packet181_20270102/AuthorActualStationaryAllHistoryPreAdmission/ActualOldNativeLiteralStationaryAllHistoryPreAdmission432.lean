import ActualOldNativeLiteralScheduledCommonPreChoice432
import ActualOldNativeLiteralStationaryHistoryCoupling432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open MeasureTheory
open scoped BigOperators
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 3000000

/-- Actual all-admitted-finite-history pre-reserve scheduling. One
common selector, then a common block L, then a noise cutoff, then a
terminal inverse-coupling threshold, independent of depth and periods.
At every actual chronological cut the prior pole split and uniform
admission are those of the literal prefix, the stage row and widths
are those of the actual adjacent indices and suffix coupling. -/
theorem actualOldNativeLiteralStationaryAllHistoryPreAdmission432
    (Jmax:ℕ)(κmin D δ bf bc:ℝ)
    (hmin:0<κmin)(hD:0≤D)(hδ:0<δ)(hbf:0<bf)
    (hDen:∀ε:ℤ,ε=1 ∨ ε= -1→∀a:Fin 4,∀p:HistMomentum,‖p‖≤6→
      ‖(((ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p a))))⁻¹‖≤D):
    ∃Rsel L0:ℝ,0<Rsel∧1≤L0∧∀L:ℕ,L0≤(L:ℝ)→
      ∃W0:ℝ,0<W0∧∀W:ℝ,W0≤W→∃X0:ℝ,∀xTerminal:ℝ,X0≤xTerminal→
      ∀Jstart:ℕ,Jstart≤Jmax→∀pre post:List ActualOrdinaryHistoryStep,∀s:ActualOrdinaryHistoryStep,
        ActualHistOrdinaryAppendAdmitted432 Jstart (pre++s::post)→s.L=L→
        let J:=actualHistCurrentJ432 Jstart pre
        let K:=s.J
        let x:=actualOldNativeStationaryHistoryCoupling432 xTerminal post
        let v:=actualOldNativeStationaryHistoryRows432 xTerminal bf bc Rsel s post
        let r:=actualOldNativeLiteralStationaryRadius432 x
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
        ActualHistUniformAdmission432 J pre ∧ ActualHistUniformAdmission432 K (pre++[s])∧
        actualOldDiagonalHistory432 (pre++[s])=actualOrdinaryPoleStep (actualOldDiagonalHistory432 pre) s∧
        v.t=actualOldNativeLiteralStationaryWidth432 (actualOldNativeStationaryHistoryCoupling432 xTerminal (s::post))∧
        v.tc=actualOldNativeLiteralStationaryWidth432 x∧
        0<v.t∧0<v.tc∧v.tc≤2*v.t∧(1/2:ℝ)≤v.tc/v.t∧
        0<v.rsel∧v.rsel⁻¹≤η/2∧v.rsel*Real.log (2/v.t)≤(L:ℝ)*(r-1)∧
        actualOldNativeC3BlockSquareThreshold432 J κmin D≤(L:ℝ)^2∧
        24*(36*Kf*G)*Ccap≤(L:ℝ)^2*(Real.sqrt row.cdfine*δ)∧
        12*(36*Kf*G)*Ccap*Real.sqrt row.cdfine≤(L:ℝ)^2*v.bf∧
        24*(36*Kf*G)*Ccap*Ecap*(256*256*(max 1 v.rsel)^4+1)≤(L:ℝ)^2*v.bf∧
        24*(36*Kn*G)*Ccap≤Real.sqrt κmin*W:=by
  obtain ⟨Rsel,L0,hR,hL0,hL⟩:=actualOldNativeLiteralScheduledCommonPreChoice432 Jmax κmin D δ bf hmin hD hδ hbf hDen
  refine ⟨Rsel,L0,hR,hL0,fun L hLL=>?_⟩
  obtain ⟨W0,hW0,hW⟩:=hL (L:ℝ) hLL
  refine ⟨W0,hW0,fun W hWW=>?_⟩
  have hLn:1≤L:=by exact_mod_cast hL0.trans hLL
  obtain ⟨Xsel,hSel⟩:=actualOldNativeLiteralSelectorSchedule432 (L:ℝ) Rsel (hL0.trans hLL) hR.le
  obtain ⟨Xrate,hRate⟩:=actualOldNativeLiteralStationaryWidthsComparable432 L hLn
  refine ⟨max Xsel Xrate,fun xTerminal hx Jstart hJstart pre post s hA hsL=>?_⟩
  subst L
  let J:=actualHistCurrentJ432 Jstart pre
  let x:=actualOldNativeStationaryHistoryCoupling432 xTerminal post
  let v:=actualOldNativeStationaryHistoryRows432 xTerminal bf bc Rsel s post
  have hP:=actualOldNativeScheduledLiteralHistoryPrefix432 Jstart Jmax hJstart pre post s hA
  have hxl:xTerminal≤x:=actualOldNativeStationaryHistoryCouplingLower432 xTerminal post
  have hxs:Xsel≤x:=(le_max_left _ _).trans (hx.trans hxl)
  have hxr:Xrate≤x:=(le_max_right _ _).trans (hx.trans hxl)
  have hh:=hW W hWW J s.J hP.2.1 hP.2.2.2.2.1 hP.2.2.2.2.2.1 hP.2.2.2.2.2.2.1
  have hp:=hh.2.2.1 v le_rfl rfl
  have ht:=hSel x hxs
  have hrat:=hRate x hxr
  have hRow:=actualOldNativeStationaryHistoryRowsExact432 xTerminal bf bc Rsel s post
  exact ⟨hP.1,hP.2.2.2.2.2.2.2.1,hP.2.2.2.2.2.2.2.2,hRow.1,hRow.2,
    ht.1,hrat.2.1,hrat.2.2.1,hrat.2.2.2.1,hR,hh.1,ht.2,hh.2.1,hp.1,hp.2.1,hp.2.2,hh.2.2.2⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralStationaryAllHistoryPreAdmission432
