import ActualOrdinaryPhysicalQuotientCurl432
import ActualOrdinaryBareUniformMetric432

/-! Actual ordinary-only high alias energy after literal gauge
quotient. The before-L inherited raw metric supplies the lower,
and the actual fine Δ pays the μ² term. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators

theorem actualOrdinaryAliasDeltaReal432 (k:HistMomentum)(hr:∀i,(k i).im=0):
    histDelta k=((∑i:Fin 4,Complex.normSq (histQ k i)):ℝ):=by
  unfold histDelta
  simp_rw [actualHistQStarReal432 k hr,Complex.mul_conj]
  push_cast
  rfl

theorem actualOrdinaryQuotientHighDeltaLower432 (step:ActualOrdinaryHistoryStep)
    (hOdd:step.L%2=1)(p:HistMomentum)
    (hr:∀i,(p i).im=0)(hx:∀i,|(p i).re|≤3*Real.pi/2)
    (l:HistAlias step.L)(hl:l≠histPrincipalAlias step.L step.hL):
    1/(288*(step.L:ℝ)^2)≤(histDelta (histAliasMomentum step.L p l)).re:=by
  let k:=histAliasMomentum step.L p l
  have hk:∀i,(k i).im=0:=by intro i; simp [k,histAliasMomentum,Complex.div_natCast_im,hr]
  have h:=actualHistNormalizedAliasDenominator432 1 step.L (by decide) hOdd p l hl hx
    (by intro i; rw [hr i,abs_zero]; norm_num)
  simp [histScale] at h
  change (1+actualHistAliasSquare432 step.L l)/(288*(step.L:ℝ)^2)≤‖histDelta k‖ at h
  rw [actualOrdinaryAliasDeltaReal432 k hk,Complex.norm_of_nonneg (by
    exact Finset.sum_nonneg (fun i _=>Complex.normSq_nonneg _))] at h
  rw [actualOrdinaryAliasDeltaReal432 k hk,Complex.ofReal_re]
  have hsq:0≤actualHistAliasSquare432 step.L l:=by unfold actualHistAliasSquare432; positivity
  exact (div_le_div_of_nonneg_right (by linarith [hsq])
    (by positivity:0≤288*(step.L:ℝ)^2)).trans h

theorem actualOrdinaryBareQuotientRawMetricRealLower432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (k:HistMomentum)(hr:ActualHistoryRealCube432 k)
    (hk:k∈actualHistoryComplexBox432 (actualBareUniformHWidth432 J κmin))
    (f:HistTwo):
    actualBareUniformMetricLower432 J κmin≤
      (actualRegularHentry (actualOrdinaryBareDiagonalHistory432 steps) k f).re:=by
  have hL:∀s∈steps,1<s.L:=fun s hs=>by have h:=(actualHistAdmissionWidths432 J steps hA s hs).2.1; omega
  have hκ':∀s∈steps,0<s.κ:=fun s hs=>hmin.trans_le (hκ s hs)
  obtain ⟨r,hrP,hrE⟩:=actualOrdinaryBareHentryPositive432 steps hL hκ' k hr f
  have h:= (actualOrdinaryBareUniformMetricEntryBounds432 J steps hA hJ κmin hmin hκ k hk f).1
  rw [hrE,Complex.norm_of_nonneg hrP.le] at h
  rw [hrE,Complex.ofReal_re]
  exact h

theorem actualOrdinaryBareQuotientHighModeEnergy432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (step:ActualOrdinaryHistoryStep)(hOdd:step.L%2=1)(p:HistMomentum)
    (a:HistAlias step.L→Fin 4→ℂ)(χ:ℂ)
    (hr:∀i,(p i).im=0)(hx:∀i,|(p i).re|≤3*Real.pi/2)
    (l:HistAlias step.L)(hl:l≠histPrincipalAlias step.L step.hL)
    (hkR:ActualHistoryRealCube432 (histAliasMomentum step.L p l))
    (hk:histAliasMomentum step.L p l∈actualHistoryComplexBox432 (actualBareUniformHWidth432 J κmin)):
    let k:=histAliasMomentum step.L p l
    let v:=actualOrdinaryQuotientFine432 step p a χ l
    actualBareUniformMetricLower432 J κmin*
      (((histDelta k).re+(1/(step.L:ℝ))^2)*actualOrdinaryAliasPotentialNormSq432 v)≤
      289*(actualHistorySixFaceGram432 (actualOrdinaryBareDiagonalHistory432 steps) k v v).re:=by
  dsimp only
  let k:=histAliasMomentum step.L p l
  let v:=actualOrdinaryQuotientFine432 step p a χ l
  let h:=actualBareUniformMetricLower432 J κmin
  have hH:∀f:HistTwo,h≤(actualRegularHentry (actualOrdinaryBareDiagonalHistory432 steps) k f).re:=
    actualOrdinaryBareQuotientRawMetricRealLower432 J steps hA hJ κmin hmin hκ k hkR hk
  have hCurv:=actualOrdinarySixFaceRawGramLower432
    (actualOrdinaryBareDiagonalHistory432 steps) k v h hH
  rw [actualOrdinaryAliasCurlHighTransverse432 step hOdd p a χ hr hx l hl] at hCurv
  have hd:=actualOrdinaryQuotientHighDeltaLower432 step hOdd p hr hx l hl
  have hL:0<(step.L:ℝ):=by exact_mod_cast step.hL
  have hμ:(1/(step.L:ℝ))^2≤288*(histDelta k).re:=by
    have hd':1≤(histDelta k).re*(288*(step.L:ℝ)^2):=
      (div_le_iff₀ (by positivity)).mp hd
    rw [div_pow,one_pow]
    apply (div_le_iff₀ (by positivity:(0:ℝ)<(step.L:ℝ)^2)).mpr
    simpa [mul_assoc,mul_left_comm,mul_comm] using hd'
  have hv:0≤actualOrdinaryAliasPotentialNormSq432 v:=Finset.sum_nonneg (fun i _=>Complex.normSq_nonneg _)
  have hh:0≤h:=by
    unfold h actualBareUniformMetricLower432
    have hG:=actualBareUniformGhatUpperPositive432 J κmin hmin
    have hS:=actualBareUniformHScalarUpperPositive432 J κmin hmin
    positivity
  calc
    _≤h*(289*(histDelta k).re*actualOrdinaryAliasPotentialNormSq432 v):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith [hμ]) hv) hh
    _=289*(h*((histDelta k).re*actualOrdinaryAliasPotentialNormSq432 v)):=by ring
    _≤_:=mul_le_mul_of_nonneg_left hCurv (by norm_num)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryBareQuotientHighModeEnergy432
