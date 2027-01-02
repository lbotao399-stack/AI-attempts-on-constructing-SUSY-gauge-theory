import ActualOldNativeScheduledBeforeLScalarPrices432
import ActualOldNativeOwnerStageChoice432
import ActualOldNativeBoxLinearThreshold432
import ActualOldNativeLiteralT0RectAdmission432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000

/-- Exact affected fine and noise scalar thresholds of the original
literal T0 stage. Its Kbox=2(J+3)+3 is independent of L; thus the
actual Z and QB numerator are selected before L. The noise threshold
can use a true fixed upper bound of the actual step κ, not merely a
lower bound. No uniform choice for arbitrarily unbounded κ is claimed. -/
theorem actualOldNativeLiteralT0AffectedBeforeL432
    (J K:ℕ)(κmin κmax D δQ bf:ℝ)
    (hmin:0<κmin)(hbf:0<bf)(hQ:0<δQ)
    (hc:0<(actualOldNativeC3CompleteScheduledRow432 J K κmin D).cdfine)
    (hKn:0≤actualOldNativeScheduledMnCap432 J K κmin D)
    (hKec:0≤actualOldHistUniformEllCap432 K κmin (actualOldNativeScheduledOutEllRow432 J K κmin D)):
    let row:=actualOldNativeC3CompleteScheduledRow432 J K κmin D
    let η:=actualOldNativeScheduledFiveRate432 J K κmin D
    let Kf:=actualOldNativeScheduledMfCap432 J K κmin D
    let Kn:=actualOldNativeScheduledMnCap432 J K κmin D
    let Ke:=actualOldHistUniformEllCap432 J κmin row
    let Kec:=actualOldHistUniformEllCap432 K κmin (actualOldNativeScheduledOutEllRow432 J K κmin D)
    let Ggeo:=actualOldNativeLiftGeom432 η
    let Hgeo:=actualOldNativeLiftGeom432 (η/2)
    let Ecap:=3*(Fintype.card HistTwo:ℝ)*Ke*Ggeo
    let ECcap:=3*(Fintype.card HistTwo:ℝ)*Kec*Ggeo
    let Wcap:=3*(Fintype.card HistTwo:ℝ)*Kec*Hgeo
    let Cc:=2*(Real.sqrt row.cdout+Wcap)
    let QB:=36*Kf*Ggeo
    let BcolN:=36*Kn*Ggeo
    ∃L0:ℝ,1≤L0∧∀L:ℝ,L0≤L→∃W0:ℝ,0<W0∧∀W:ℝ,W0≤W→
      ∀step:ActualOrdinaryHistoryStep,step.J=K→(step.L:ℝ)=L→step.κ≤κmax→
        let Kbox:=actualOldNativeLiteralT0RectBox432 step
        let Z:=18*actualOldT0BoxPriceConstant432 K δQ*(2*((Kbox+2:ℕ):ℝ)+1)^4
        16*(Cc*(3*QB*(Real.sqrt row.cdfine+Ecap)+(Real.sqrt row.cdout+ECcap)*Z)+(row.cdout/4)*Z)≤(step.L:ℝ)*bf∧
        8*(Cc*(3*BcolN*Real.sqrt step.κ+(Real.sqrt row.cdout+ECcap)*1458)+(row.cdout/4)*1458)≤κmin*W:=by
  intro row η Kf Kn Ke Kec Ggeo Hgeo Ecap ECcap Wcap Cc QB BcolN
  let Z:=18*actualOldT0BoxPriceConstant432 K δQ*(2*((actualOldT0BoxK432 K+2:ℕ):ℝ)+1)^4
  let F0:=Cc*(3*QB*(Real.sqrt row.cdfine+Ecap)+(Real.sqrt row.cdout+ECcap)*Z)+(row.cdout/4)*Z
  let N0:=Cc*(3*BcolN*Real.sqrt κmax+(Real.sqrt row.cdout+ECcap)*1458)+(row.cdout/4)*1458
  obtain ⟨L0,hL0,hL⟩:=actualOldNativeOwnerChooseBlock432 1 row.cdfine bf 0 0 0 F0 0
    (by norm_num) hc hbf
  refine ⟨L0,hL0,fun L hLL=>?_⟩
  obtain ⟨W0,hW0,hW⟩:=actualOldNativeOwnerChooseNoise432 κmin 0 N0 hmin
  refine ⟨W0,hW0,fun W hWW step hK hLs hκ=>?_⟩
  intro Kbox Zstep
  have hbox:Kbox=actualOldT0BoxK432 K:=by
    unfold Kbox actualOldNativeLiteralT0RectBox432 actualOldT0BoxK432
    omega
  have hZ:Zstep=Z:=by unfold Zstep Z;rw [hbox]
  have hC:0≤Cc:=by unfold Cc Wcap Hgeo actualOldNativeLiftGeom432;positivity
  have hN:0≤BcolN:=by unfold BcolN Ggeo actualOldNativeLiftGeom432;positivity
  have hdiff:3*BcolN*Real.sqrt step.κ≤3*BcolN*Real.sqrt κmax:=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hκ) (by positivity)
  have hN0:Cc*(3*BcolN*Real.sqrt step.κ+(Real.sqrt row.cdout+ECcap)*1458)+(row.cdout/4)*1458≤N0:=by
    unfold N0
    exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add hdiff le_rfl) hC) le_rfl
  constructor
  · rw [hZ,hLs]
    exact (hL L hLL).2.2.2.1
  · exact (mul_le_mul_of_nonneg_left hN0 (by norm_num)).trans (hW W hWW).2
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralT0AffectedBeforeL432
