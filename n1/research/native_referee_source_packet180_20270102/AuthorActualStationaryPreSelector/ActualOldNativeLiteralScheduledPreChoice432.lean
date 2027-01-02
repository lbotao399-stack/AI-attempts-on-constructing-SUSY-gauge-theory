import ActualOldNativeScheduledBeforeLScalarPrices432
import ActualOldNativePhysicalEndpointMass432
import ActualOldNativeOwnerStageChoice432
import ActualOldRegisteredOrdinaryInputCoreUnified432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000

/-- The exact original scheduled pre-reserve numerators, with a fixed
selector scale chosen before L. The fine threshold bf is the given
positive pre-block parameter; no chosen physical field or period enters.
The noise threshold is chosen afterwards. -/
theorem actualOldNativeLiteralScheduledPreChoice432
    (J K:ℕ)(κmin D δ bf:ℝ)
    (hmin:0<κmin)(hδ:0<δ)(hbf:0<bf)
    (hc:0<(actualOldNativeC3CompleteScheduledRow432 J K κmin D).cdfine)
    (hη:0<actualOldNativeScheduledFiveRate432 J K κmin D):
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
    ∃Rsel:ℝ,0<Rsel∧Rsel⁻¹≤η/2∧
      ∃L0:ℝ,1≤L0∧∀L:ℝ,L0≤L→
        (∀v:ActualPhysicalRowScalars,bf≤v.bf→v.rsel=Rsel→
          24*(36*Kf*G)*Ccap≤L^2*(Real.sqrt row.cdfine*δ)∧
          12*(36*Kf*G)*Ccap*Real.sqrt row.cdfine≤L^2*v.bf∧
          24*(36*Kf*G)*Ccap*Ecap*(256*256*(max 1 v.rsel)^4+1)≤L^2*v.bf)∧
        actualOldNativeC3BlockSquareThreshold432 J κmin D≤L^2∧
        ∃W0:ℝ,0<W0∧∀W:ℝ,W0≤W→24*(36*Kn*G)*Ccap≤Real.sqrt κmin*W:=by
  intro row η Kf Kn Ke Kec G H Ecap Ccap
  let Rsel:=2/η
  have hR:0<Rsel:=div_pos (by norm_num) hη
  have hRinv:Rsel⁻¹≤η/2:=by unfold Rsel;rw [inv_div]
  refine ⟨Rsel,hR,hRinv,?_⟩
  obtain ⟨L0,hL0,hL⟩:=actualOldNativeOwnerChooseBlock432 δ row.cdfine bf
    (24*(36*Kf*G)*Ccap) (12*(36*Kf*G)*Ccap*Real.sqrt row.cdfine)
    (24*(36*Kf*G)*Ccap*Ecap*(256*256*(max 1 Rsel)^4+1)) 0
    (actualOldNativeC3BlockSquareThreshold432 J κmin D) hδ hc hbf
  refine ⟨L0,hL0,fun L hL0L=>?_⟩
  have hp:=hL L hL0L
  refine ⟨?_,hp.2.2.2.2,?_⟩
  · intro v hv hr
    have hb:L^2*bf≤L^2*v.bf:=mul_le_mul_of_nonneg_left hv (sq_nonneg L)
    refine ⟨hp.1,hp.2.1.trans hb,?_⟩
    rw [hr]
    exact hp.2.2.1.trans hb
  · obtain ⟨W0,hW0,hW⟩:=actualOldNativeOwnerChooseNoise432 κmin (24*(36*Kn*G)*Ccap) 0 hmin
    exact ⟨W0,hW0,fun W h=> (hW W h).1⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralScheduledPreChoice432
