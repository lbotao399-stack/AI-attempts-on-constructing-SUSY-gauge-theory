import ActualOldFineComplementRelativeAlias432
import ActualOldUniformTAliasReality432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators ComplexOrder MatrixOrder
def actualOldFineComplementRelativeConst432 (J K:ℕ)(κmin w:ℝ):ℝ:=
  64*(144*actualOldFineComplementRealConst432 J K κmin w*
    actualOldHistUniformMetricUpper432 K κmin)^2
theorem actualOldFineComplementUniformRelativeAliases432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (w:ℝ)(hw:0<w)(hwU:w≤actualOldNativeTUniformWidth432 J step.J κmin)
    (p:HistMomentum)(hp:ActualHistoryRealCube432 p)(hbox:∀i,|(p i).re|≤Real.pi)
    (l:HistAlias step.L)(u:HistTwo→ℂ):
    let S:=actualOldDiagonalHistory432 steps
    actualHistVecNormSq432 (actualOrdinaryFineComplement432 S step p l*ᵥu)≤
      actualOldFineComplementRelativeConst432 J step.J κmin w/(step.L:ℝ)^6*
      actualHistAliasWeight432 step.L (step.J-1) l^2*
      actualHistVecNormSq432 (actualOrdinaryCoarseComplement432 S step p*ᵥu):=by
  let S:=actualOldDiagonalHistory432 steps
  let O:=actualOrdinaryPoleStep S step
  let K:=step.J
  let d:=actualOldFineComplementRealConst432 J K κmin w/(step.L:ℝ)^3*
      actualHistAliasWeight432 step.L (K-1) l
  let H:=actualOldHistUniformMetricUpper432 K κmin
  have hD:0≤d:=by
    have h:0<actualOldHistUniformMetricLower432 J κmin:=actualOldHistUniformMetricLowerPositive432 J κmin hmin
    have hLp:0<(step.L:ℝ):=by exact_mod_cast step.hL
    dsimp [d,actualOldFineComplementRealConst432,actualOldFineComplementBoxConst432,actualHistAliasWeight432]
    positivity
  have hH:0≤H:=by
    have hm:=actualHistUniformPrincipalmPositive432 K
    have hhl:=actualOldHistUniformHRealLowerPositive432 K κmin hmin
    unfold H actualOldHistUniformMetricUpper432
    positivity
  have hAO:ActualHistUniformAdmission432 K (steps++[step]):=
    actualHistUniformAdmissionSnoc432 J steps step hA hOdd hL hK hJK hKJ
  have hκO:∀s∈steps++[step],κmin≤s.κ:=by
    intro s hs
    rcases List.mem_append.mp hs with hs|hs
    · exact hκ s hs
    · have he:s=step:=by simpa using hs
      subst s;exact hκs
  have hLs:∀s∈steps,1<s.L:=fun s hs=>by have h:=(actualHistAdmissionWidths432 J steps hA s hs).2.1;omega
  have hLo:∀s∈steps++[step],1<s.L:=fun s hs=>by have h:=(actualHistAdmissionWidths432 K (steps++[step]) hAO s hs).2.1;omega
  have hκ0:∀s∈steps,0<s.κ:=fun s hs=>hmin.trans_le (hκ s hs)
  have hκo:∀s∈steps++[step],0<s.κ:=fun s hs=>hmin.trans_le (hκO s hs)
  have hwO:w≤actualOldHistUniformHWidth432 K κmin:=(hwU.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hpW:p∈actualHistoryComplexBox432 w:=fun i=>⟨(hbox i).trans_lt (by linarith),(by simp [(hp i).1,hw])⟩
  have hM:∀a b,‖actualRegularHsymbol O p a b‖≤H:=by
    intro a b
    dsimp [O,S]
    rw [←actualOldNativeHistorySnoc432,actualRegularHsymbol,Matrix.diagonal_apply]
    split
    · exact (actualOldDiagonalHistoryUniformMetricEntryBounds432 K (steps++[step]) hAO (by omega)
        κmin hmin hκO p (actualOldNativeThinBoxMono432 w _ hwO p hpW) a).2
    · simpa using hH
  have hT:ActualOrdinaryCorrectedTTransferAt432 S step p:=
    actualOrdinaryBareCorrectedTRealTransfer432 steps step hκ0 (hmin.trans_le hκs) (by omega) p hp
  have hHi:IsUnit (actualRegularHsymbol S (histAliasMomentum step.L p l)):=
    (actualOldDiagonalHistoryHPosDefReal432 steps hLs hκ0 _
      (actualHistoryAliasRealCube432 step.L step.hL p hp l)).isUnit
  have hO:IsUnit (actualRegularHsymbol O p):=by
    dsimp [O,S];rw [←actualOldNativeHistorySnoc432]
    exact (actualOldDiagonalHistoryHPosDefReal432 (steps++[step]) hLo hκo p hp).isUnit
  have hh:=actualOldFineComplementRelativeAlias432 S step p l d H hD hH
    (fun a b=>actualOldFineComplementUniformRealCap432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs w hw hwU p hp hbox l a b)
    hM hT hHi hO u
  exact hh.trans_eq (by unfold actualOldFineComplementRelativeConst432;dsimp [d,H,K];ring)
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldFineComplementUniformRelativeAliases432
