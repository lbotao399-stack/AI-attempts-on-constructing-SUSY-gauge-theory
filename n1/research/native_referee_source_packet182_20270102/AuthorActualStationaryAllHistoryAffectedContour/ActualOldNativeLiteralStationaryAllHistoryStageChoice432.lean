import ActualOldNativeLiteralStationaryAllHistoryPreAdmission432
import ActualOldNativeLiteralT0AffectedCommonHistoryChoice432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open MeasureTheory
open scoped BigOperators
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 3000000

/-- One before-period choice shared by the literal all-history selector,
pre-reserve row prices, and actual affected fine/noise constants. All
inputs are the same original prefix, step and suffix, and the true
step κ must lie below the fixed admitted κmax. -/
theorem actualOldNativeLiteralStationaryAllHistoryStageChoice432
    (Jmax:ℕ)(κmin κmax D δ δQ bf bc:ℝ)
    (hmin:0<κmin)(hD:0≤D)(hδ:0<δ)(hQ:0<δQ)(hbf:0<bf)
    (hDen:∀ε:ℤ,ε=1 ∨ ε= -1→∀a:Fin 4,∀p:HistMomentum,‖p‖≤6→
      ‖(((ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p a))))⁻¹‖≤D):
    ∃Rsel L0:ℝ,0<Rsel∧1≤L0∧∀L:ℕ,L0≤(L:ℝ)→
      ∃W0:ℝ,0<W0∧∀W:ℝ,W0≤W→∃X0:ℝ,∀xTerminal:ℝ,X0≤xTerminal→
      ∀Jstart:ℕ,Jstart≤Jmax→∀pre post:List ActualOrdinaryHistoryStep,∀s:ActualOrdinaryHistoryStep,
        ActualHistOrdinaryAppendAdmitted432 Jstart (pre++s::post)→s.L=L→s.κ≤κmax→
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
        let ECcap:=3*(Fintype.card HistTwo:ℝ)*Kec*G
        let Cc:=2*Ccap
        let QB:=36*Kf*G
        let BcolN:=36*Kn*G
        let Kbox:=actualOldNativeLiteralT0RectBox432 s
        let Z:=18*actualOldT0BoxPriceConstant432 K δQ*(2*((Kbox+2:ℕ):ℝ)+1)^4
        (ActualHistUniformAdmission432 J pre ∧ ActualHistUniformAdmission432 K (pre++[s])∧
        actualOldDiagonalHistory432 (pre++[s])=actualOrdinaryPoleStep (actualOldDiagonalHistory432 pre) s∧
        v.t=actualOldNativeLiteralStationaryWidth432 (actualOldNativeStationaryHistoryCoupling432 xTerminal (s::post))∧
        v.tc=actualOldNativeLiteralStationaryWidth432 x∧
        0<v.t∧0<v.tc∧v.tc≤2*v.t∧(1/2:ℝ)≤v.tc/v.t∧
        0<v.rsel∧v.rsel⁻¹≤η/2∧v.rsel*Real.log (2/v.t)≤(L:ℝ)*(r-1)∧
        actualOldNativeC3BlockSquareThreshold432 J κmin D≤(L:ℝ)^2∧
        24*(36*Kf*G)*Ccap≤(L:ℝ)^2*(Real.sqrt row.cdfine*δ)∧
        12*(36*Kf*G)*Ccap*Real.sqrt row.cdfine≤(L:ℝ)^2*v.bf∧
        24*(36*Kf*G)*Ccap*Ecap*(256*256*(max 1 v.rsel)^4+1)≤(L:ℝ)^2*v.bf∧
        24*(36*Kn*G)*Ccap≤Real.sqrt κmin*W)∧
        (16*(Cc*(3*QB*(Real.sqrt row.cdfine+Ecap)+(Real.sqrt row.cdout+ECcap)*Z)+(row.cdout/4)*Z)≤(s.L:ℝ)*bf∧
        8*(Cc*(3*BcolN*Real.sqrt s.κ+(Real.sqrt row.cdout+ECcap)*1458)+(row.cdout/4)*1458)≤κmin*W):=by
  obtain ⟨Rsel,Lpre,hR,hLpre,hPre⟩:=actualOldNativeLiteralStationaryAllHistoryPreAdmission432 Jmax κmin D δ bf bc hmin hD hδ hbf hDen
  obtain ⟨Laff,hLaff,hAff⟩:=actualOldNativeLiteralT0AffectedCommonHistoryChoice432 Jmax κmin κmax D δQ bf hmin hD hbf hQ hDen
  let L0:=max Lpre Laff
  refine ⟨Rsel,L0,hR,hLpre.trans (le_max_left _ _),fun L hLL=>?_⟩
  obtain ⟨Wpre,hWpre,hWp⟩:=hPre L ((le_max_left _ _).trans hLL)
  obtain ⟨Waff,hWaff,hWa⟩:=hAff L ((le_max_right _ _).trans hLL)
  let W0:=max Wpre Waff
  refine ⟨W0,hWpre.trans_le (le_max_left _ _),fun W hWW=>?_⟩
  obtain ⟨X0,hX⟩:=hWp W ((le_max_left _ _).trans hWW)
  refine ⟨X0,fun xTerminal hx Jstart hJs pre post s hA hLs hκ=>?_⟩
  exact ⟨hX xTerminal hx Jstart hJs pre post s hA hLs,hWa W ((le_max_right _ _).trans hWW) Jstart hJs pre post s hA hLs hκ⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralStationaryAllHistoryStageChoice432
