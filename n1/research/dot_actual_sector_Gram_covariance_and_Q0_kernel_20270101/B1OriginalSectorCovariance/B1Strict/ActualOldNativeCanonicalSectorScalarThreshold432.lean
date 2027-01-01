import ActualOldNativeAllChannelCanonicalFloorFromOriginalSector432
import ActualOldNativeAllChannelCopiedWeakGaugeUniform432
import ActualOldNativeRawComparisonThreshold432

/-! The same sector lower/upper macro numerical thresholds can be chosen
before all periods: one positive scalar cutoff pays both original raw
comparison tests, the actual signed weak chart, and the actual held
floor. No physical source or cutoff-region registration assumed. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}

theorem actualOldNativeCanonicalSectorScalarThreshold432(row:ActualOrdinaryRowConstants)
    (P D K:ℕ)(ε δF δQ:ℝ)(hε:0<ε)(hcd:0<row.cdfine)(hκ:0<step.κ)(hL2:2≤step.L)
    (hF:0<δF)(hFs:δF≤actualOldNativeRawBorelUniformThreshold432)(hQ:0<δQ)(hQs:δQ≤1):
    ∃A0:ℝ,0<A0∧∀A:ℝ,0≤A→A<A0→
      A<Classical.choose (actualOldNativeAllChannelCanonicalFloorFromOriginalSector432
        (step:=step) (I:=I) row P δF δQ hcd hκ hL2 hF hFs hQ hQs)∧
      3*(K:ℝ)*actualOldNativeRawFineComparisonChordCap432 step K A<1∧
      3*(K:ℝ)*actualOldNativeRawFineComparisonChordCap432 step K A<δF∧
      actualOldNativeOriginalWeakComparisonFinalCap432 step D K A≤Classical.choose
        (actualOldNativeAllChannelCopiedWeakGaugeUniform432 (step:=step) (I:=I) P ε δF δQ hε hF hFs hQ hQs):=by
  let lo:=Classical.choose (actualOldNativeAllChannelCanonicalFloorFromOriginalSector432
        (step:=step) (I:=I) row P δF δQ hcd hκ hL2 hF hFs hQ hQs)
  let up:=Classical.choose (actualOldNativeAllChannelCopiedWeakGaugeUniform432
        (step:=step) (I:=I) P ε δF δQ hε hF hFs hQ hQs)
  have hlo:0<lo:=(Classical.choose_spec (actualOldNativeAllChannelCanonicalFloorFromOriginalSector432
        (step:=step) (I:=I) row P δF δQ hcd hκ hL2 hF hFs hQ hQs)).1
  have hup:0<up:=(Classical.choose_spec (actualOldNativeAllChannelCopiedWeakGaugeUniform432
        (step:=step) (I:=I) P ε δF δQ hε hF hFs hQ hQs)).1
  obtain ⟨raw,hraw,hrawprop⟩:=actualOldNativeRawFineComparisonThreshold432 step K δF hF
  obtain ⟨C,hC,hbound⟩:=actualOldNativeOriginalWeakComparisonLinearRadius432 step K
  let R:ℝ:=1+C*((D:ℝ)+1)
  have hR:0<R:=by unfold R;positivity
  let A0:=min lo (min raw (up/R))
  have hA0:0<A0:=lt_min hlo (lt_min hraw (div_pos hup hR))
  refine ⟨A0,hA0,?_⟩
  intro A hA hsmall
  have ha:A<lo:=hsmall.trans_le (min_le_left _ _)
  have hb:A<raw:=hsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hc:A<up/R:=hsmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hδ:=hrawprop A hA hb
  refine ⟨ha,hδ.1,hδ.2,?_⟩
  have hlt:A*R<up:=(lt_div_iff₀ hR).mp hc
  have he:C*((D:ℝ)+1)*A≤A*R:=by unfold R;nlinarith only [hA]
  exact (hbound D A hA).trans (he.trans hlt.le)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalSectorScalarThreshold432
