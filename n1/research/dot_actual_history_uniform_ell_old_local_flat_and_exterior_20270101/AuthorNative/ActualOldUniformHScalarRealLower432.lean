import ActualOldUniformGhatBounds432
import ActualHistoryUniformHScalarRealLower432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
theorem actualOldDiagonalHistorySRealQuadraticUpper432
    (steps:List ActualOrdinaryHistoryStep)(p:HistMomentum)(hr:∀i,(p i).im=0):
    ((actualOldDiagonalHistory432 steps).s p).re≤∑i:Fin 4,(p i).re^2:=by
  let C:=actualHistCumulative432 steps
  let P:=C.width
  let q:=histScale P p
  have hC:=actualOrdinaryBareCumulativePrincipal432 steps
  have hPr:0<(P:ℝ):=by exact_mod_cast hC.pos
  have hqr:∀i,(q i).im=0:=by intro i; simp [q,histScale,Complex.div_natCast_im,hr]
  have hRe:∀i,(q i).re=(p i).re/((P:ℝ)):=by
    intro i
    simp [q,histScale,Complex.div_natCast_re]
  have hQ:∀i,‖histQ q i‖≤|(p i).re|/((P:ℝ)):=by
    intro i
    have he:q i=(((p i).re/((P:ℝ)):ℝ):ℂ):=by
      change q i=Complex.ofReal ((p i).re/((P:ℝ)))
      apply Complex.ext
      · rw [Complex.ofReal_re,hRe i]
      · rw [Complex.ofReal_im,hqr i]
    unfold histQ
    rw [he]
    simpa [abs_div,abs_of_pos (by positivity : 0<(P:ℝ)),Real.norm_eq_abs] using
      (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=(p i).re/((P:ℝ))))
  rw [actualOldHistorySourceEqual432,hC.s]
  change ((P:ℂ)^2*histDelta q).re≤_
  calc
    _=(P:ℝ)^2*(histDelta q).re:=by
      simp [pow_two,Complex.mul_re,Complex.mul_im]
    _=(P:ℝ)^2*(∑i:Fin 4,‖histQ q i‖^2):=by rw [actualHistDeltaRealNormSum432 q hqr]
    _≤(P:ℝ)^2*(∑i:Fin 4,(|(p i).re|/((P:ℝ)))^2):=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _=>pow_le_pow_left₀ (norm_nonneg _) (hQ i) 2))
        (by positivity)
    _=_:=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [div_pow,sq_abs]
      field_simp [hPr.ne'] <;> ring

def actualOldHistUniformHRealLower432 (J:ℕ)(κmin:ℝ):ℝ:=
  min 1 (actualHistPrincipalLineLowerConst432^2/actualOldHistUniformGhatUpper432 J κmin)

theorem actualOldHistUniformHRealLowerPositive432 (J:ℕ)(κmin:ℝ)(hmin:0<κmin):
    0<actualOldHistUniformHRealLower432 J κmin:=by
  unfold actualOldHistUniformHRealLower432 actualHistPrincipalLineLowerConst432
  exact lt_min (by norm_num) (div_pos (by positivity) (actualOldHistUniformGhatUpperPositive432 J κmin hmin))

theorem actualOldDiagonalHistoryUniformHscalarRealLower432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (p:HistMomentum)(hp:p∈actualHistoryUniformOpenBox432)(hr:∀i,(p i).im=0):
    actualOldHistUniformHRealLower432 J κmin≤‖actualRegularHscalar (actualOldDiagonalHistory432 steps) p‖:=by
  let S:=actualOldDiagonalHistory432 steps
  let C:=actualOldHistUniformGhatUpper432 J κmin
  let c:=actualHistPrincipalLineLowerConst432
  have hC:0<C:=actualOldHistUniformGhatUpperPositive432 J κmin hmin
  have hc:0<c:=by unfold c actualHistPrincipalLineLowerConst432; positivity
  have hκ0:∀s∈steps,0<s.κ:=fun s hs=>hmin.trans_le (hκ s hs)
  have hReal:=actualHistoryUniformRealInside432 p hp hr
  rcases actualHistoryUniformZeroOrPuncture432 p hp hr with rfl|hP
  · have hN:=actualOldHistoryNormalized432 steps
    have hG:∀i,S.Ghat 0 i=1:=by intro i; simp [ActualDiagonalPoleSplit.Ghat,S,hN.hs,hN.ha i]
    have h0:actualRegularHscalar S 0=1:=by
      simp [actualRegularHscalar,S,hN.hb,hN.ha,hG,histQ,histQstar]
    exact (min_le_left _ _).trans (by simp [S,h0])
  · have hL:∀s∈steps,1<s.L:=fun s hs=>by have h:=(actualHistAdmissionWidths432 J steps hA s hs).2.1; omega
    have hs0:S.s p≠0:=(actualOldHistoryRealSeam432 steps hL).1 p hP
    have hPos:=actualOldHistoryPositiveSplit432 steps hκ0 p hReal
    obtain ⟨s,hs,hse⟩:=hPos.s
    have hsP:0<s:=lt_of_le_of_ne hs (by intro h; apply hs0; rw [hse,←h]; simp)
    choose G hGpos hGe using fun j=>actualHistoryGhatPositive432 S p hPos j
    have hG0:∀j,S.Ghat p j≠0:=fun j=>actualHistPosNonzero432 (actualHistoryGhatPositive432 S p hPos j)
    have hSafe:=actualOldHistoryPrincipalSafe432 steps p hReal
    have hSafeNeg:=actualOldHistoryPrincipalSafe432 steps (-p) (actualHistoryRealCubeNeg432 p hReal)
    have hGeq:∀j,G j≤C:=by
      intro j
      have hB:=actualOldDiagonalHistoryUniformGhatUpper432 J steps hA hJ κmin hmin hκ p hp j
      change ‖S.Ghat p j‖≤C at hB
      rw [hGe j,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hGpos j)] at hB
      exact hB
    have hEq:=actualRegularHscalarFromPole432 S p hs0
      (mul_ne_zero hSafe.1 hSafeNeg.1) hSafe.2.1 hG0 hSafe.2.2
    have hNum:(∑j:Fin 4,histQ p j*histQstar p j/S.Ghat p j)=
        (((∑j:Fin 4,‖histQ p j‖^2/G j):ℝ):ℂ):=by
      push_cast
      apply Finset.sum_congr rfl
      intro j _
      rw [actualHistQStarReal432 p hr j]
      change histQ p j * (starRingEnd ℂ) (histQ p j) / S.Ghat p j = _
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hGe j,Complex.ofReal_pow]
    rw [hNum,hse,←Complex.ofReal_div] at hEq
    have hS:s≤∑j:Fin 4,(p j).re^2:=by
      have ht:=actualOldDiagonalHistorySRealQuadraticUpper432 steps p hr
      change (S.s p).re≤_ at ht
      rw [show S.s p=(s:ℂ) from hse,Complex.ofReal_re] at ht
      exact ht
    have hN:c^2*(∑j:Fin 4,(p j).re^2)/C≤∑j:Fin 4,‖histQ p j‖^2/G j:=by
      rw [Finset.mul_sum,Finset.sum_div]
      apply Finset.sum_le_sum
      intro j _
      have hq:=actualHistQScaleLower432 p j (actualHistoryNumericalCubeWide432 p
        (actualHistoryUniformOpenInside432 p hp) j) 0 (by simp [hr j])
      have hq':c*|(p j).re|≤‖histQ p j‖:=by simpa [c,actualHistPrincipalLineLowerConst432] using hq
      have hq2:c^2*(p j).re^2≤‖histQ p j‖^2:=by
        have hh:=pow_le_pow_left₀ (by positivity : 0≤c*|(p j).re|) hq' 2
        simpa [mul_pow,sq_abs] using hh
      exact div_le_div₀ (by positivity) hq2 (hGpos j) (hGeq j)
    have hNumPos:0≤∑j:Fin 4,‖histQ p j‖^2/G j:=Finset.sum_nonneg (fun j _=>div_nonneg (sq_nonneg _) (hGpos j).le)
    change _≤‖actualRegularHscalar S p‖
    rw [hEq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    apply (min_le_right _ _).trans
    apply (le_div_iff₀ hsP).mpr
    calc
      _≤(c^2/C)*(∑j:Fin 4,(p j).re^2):=mul_le_mul_of_nonneg_left hS (by positivity)
      _=_:=by ring
      _≤_:=hN


end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldDiagonalHistoryUniformHscalarRealLower432
