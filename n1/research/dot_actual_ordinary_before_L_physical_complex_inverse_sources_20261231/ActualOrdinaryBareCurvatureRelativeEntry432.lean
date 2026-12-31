import ActualOrdinaryBareRawHRelative432

/-! Exact actual six-face raw curvature block relative entry
estimate. Each actual D1 slot is one signed q or zero; its
analytic transpose is one qstar. No unphysical longitudinal
mass or normalized all-alias matrix count. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix

theorem actualHistD1SlotBound432 (k:HistMomentum)(F:HistTwo)(i:Fin 4)(C:ℝ)
    (hC:0≤C)(hq:∀j:Fin 4,‖histQ k j‖≤C):
    ‖histD1 k F i‖≤C:=by
  have h:F=actualHistFace01_432∨F=actualHistFace02_432∨F=actualHistFace03_432∨
      F=actualHistFace12_432∨F=actualHistFace13_432∨F=actualHistFace23_432:=by
    revert F; decide
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> fin_cases i <;>
    simp [histD1,actualHistFace01_432,actualHistFace02_432,actualHistFace03_432,
      actualHistFace12_432,actualHistFace13_432,actualHistFace23_432,
      Finset.sum_insert,Finset.sum_singleton,Finset.filter_insert,hq,hC,norm_neg]

theorem actualHistD1SlotDifference432 (k kR:HistMomentum)(F:HistTwo)(i:Fin 4)(C:ℝ)
    (hC:0≤C)(hq:∀j:Fin 4,‖histQ k j-histQ kR j‖≤C):
    ‖histD1 k F i-histD1 kR F i‖≤C:=by
  have h:F=actualHistFace01_432∨F=actualHistFace02_432∨F=actualHistFace03_432∨
      F=actualHistFace12_432∨F=actualHistFace13_432∨F=actualHistFace23_432:=by
    revert F; decide
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> fin_cases i <;>
    simp [histD1,actualHistFace01_432,actualHistFace02_432,actualHistFace03_432,
      actualHistFace12_432,actualHistFace13_432,actualHistFace23_432,
      Finset.sum_insert,Finset.sum_singleton,Finset.filter_insert,hq,hC,←neg_sub,norm_neg]

theorem actualOrdinaryBareKEntrySix432 (steps:List ActualOrdinaryHistoryStep)
    (k:HistMomentum)(i j:Fin 4):
    actualHistCurvatureK432 (actualOrdinaryBareDiagonalHistory432 steps) k i j=
      ∑F:HistTwo,histD1 (-k) F i*
        actualRegularHentry (actualOrdinaryBareDiagonalHistory432 steps) k F*histD1 k F j:=by
  classical
  unfold actualHistCurvatureK432 actualRegularHsymbol histD1star
  simp [Matrix.mul_apply,Matrix.transpose_apply,Matrix.diagonal_apply,Finset.sum_ite_eq',mul_assoc]

def actualOrdinaryBareCurvatureEntryDiffConst432 (J:ℕ)(κmin:ℝ):ℝ:=
  6*(8*actualBareUniformMetricUpper432 J κmin+
    3*(8*actualBareUniformMetricUpper432 J κmin/actualBareUniformHWidth432 J κmin))

theorem actualOrdinaryBareCurvatureRelativeEntry432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (step:ActualOrdinaryHistoryStep)(hOdd:step.L%2=1)(p:HistMomentum)
    (hp:(fun i=>(p i).re)∈physicalMomentumBox)
    (hδ:actualX0ResidueImagSize432 p≤1)
    (hSmall:actualX0ResidueImagSize432 p<actualBareUniformHWidth432 J κmin/2)
    (l:HistAlias step.L)(i j:Fin 4):
    let k:=histAliasMomentum step.L p l
    let kR:=histAliasMomentum step.L (actualX0ResidueRealMomentum432 p) l
    ‖actualHistCurvatureK432 (actualOrdinaryBareDiagonalHistory432 steps) k i j-
      actualHistCurvatureK432 (actualOrdinaryBareDiagonalHistory432 steps) kR i j‖≤
      actualOrdinaryBareCurvatureEntryDiffConst432 J κmin*
        actualX0ResidueImagSize432 p*(actualOrdinaryGaugeSiteSymbol432 step kR).re:=by
  dsimp only
  let k:=histAliasMomentum step.L p l
  let kR:=histAliasMomentum step.L (actualX0ResidueRealMomentum432 p) l
  let δ:=actualX0ResidueImagSize432 p
  let g:ℝ:=(actualOrdinaryGaugeSiteSymbol432 step kR).re
  let s:=Real.sqrt g
  let M:=actualBareUniformMetricUpper432 J κmin
  let w:=actualBareUniformHWidth432 J κmin
  let H:=fun q F=>actualRegularHentry (actualOrdinaryBareDiagonalHistory432 steps) q F
  have hkr:∀i,(kR i).im=0:=by intro i; unfold kR; rw [actualOrdinaryAliasRealPart432]; simp
  have hg:0<g:=actualOrdinaryGaugeSiteSymbolRealPositive432 step kR hkr
  have hs:0<s:=Real.sqrt_pos.mpr hg
  have hs2:s^2=g:=Real.sq_sqrt hg.le
  have hzero:0≤δ:=by unfold δ actualX0ResidueImagSize432; positivity
  have hL:0<(step.L:ℝ):=by exact_mod_cast step.hL
  have hL1:1≤(step.L:ℝ):=by exact_mod_cast (show 1≤step.L by omega)
  have hμ:1/(step.L:ℝ)≤s:=by
    apply (Real.le_sqrt (by positivity) hg.le).mpr
    unfold g
    rw [actualOrdinaryGaugeSiteSymbolReal432 step kR hkr,Complex.ofReal_re]
    rw [actualHistDeltaRealNormSum432 kR hkr]
    positivity
  have hqR(d:Fin 4):‖histQ kR d‖≤s:=by
    apply (Real.le_sqrt (norm_nonneg _) hg.le).mpr
    unfold g
    rw [actualOrdinaryGaugeSiteSymbolReal432 step kR hkr,Complex.ofReal_re,actualHistDeltaRealNormSum432 kR hkr]
    exact (Finset.single_le_sum (fun i _=>sq_nonneg _) (Finset.mem_univ d)).trans (by positivity)
  have hqstarR(d:Fin 4):‖histQ (-kR) d‖≤s:=by
    change ‖histQstar kR d‖≤s
    rw [actualHistQStarReal432 kR hkr,norm_star]
    exact hqR d
  have hΔq(d:Fin 4):‖histQ k d-histQ kR d‖≤2*δ*s:=by
    have h:=actualOrdinaryAliasQVariation432 step p l d hδ
    have h' :|(p d).im|≤δ:=Finset.single_le_sum (fun j _=>abs_nonneg _) (Finset.mem_univ d)
    exact h.trans (by
      rw [div_eq_mul_inv]
      have hh:=mul_le_mul h' hμ (by positivity) hzero
      nlinarith [hh])
  have hΔqstar(d:Fin 4):‖histQ (-k) d-histQ (-kR) d‖≤2*δ*s:=by
    have h:=actualOrdinaryAliasQStarVariation432 step p l d hδ
    have h':|(p d).im|≤δ:=Finset.single_le_sum (fun j _=>abs_nonneg _) (Finset.mem_univ d)
    exact h.trans (by
      rw [div_eq_mul_inv]
      have hh:=mul_le_mul h' hμ (by positivity) hzero
      nlinarith [hh])
  have hq(d:Fin 4):‖histQ k d‖≤3*s:=by
    have ht:=norm_add_le (histQ kR d) (histQ k d-histQ kR d)
    rw [add_sub_cancel_left] at ht
    nlinarith [ht,hqR d,hΔq d,mul_le_mul_of_nonneg_right hδ hs.le]
  have hHdiff(F:HistTwo):‖H k F-H kR F‖≤(8*M/w)*δ:=by
    have h:=actualOrdinaryBareRawHRelative432 J steps hA hJ κmin hmin hκ step hOdd p hp hSmall l F
    obtain ⟨hw,_,_,_⟩:=actualOrdinaryBareUniformMetricAnalytic432 J steps hA hJ κmin hmin hκ
    have hM:0≤M:=by
      unfold M actualBareUniformMetricUpper432
      have h:=actualBareUniformHRealLowerPositive432 J κmin hmin
      positivity
    exact h.trans (div_le_self (by positivity) hL1)
  have hH(F:HistTwo):‖H k F‖≤M:=by
    have hRalias:=actualA0FineAliasMomentumInBox432 step hOdd (fun i=>(p i).re) hp l
    have hRe(d:Fin 4):(k d).re=physicalAliasMomentum step.L (fun i=>(p i).re) l d:=by
      simp [k,histAliasMomentum,physicalAliasMomentum,Complex.div_natCast_re,Int.cast_sub]
    obtain ⟨hw,_,_,_⟩:=actualOrdinaryBareUniformMetricAnalytic432 J steps hA hJ κmin hmin hκ
    have hk:k∈actualHistoryComplexBox432 w:=by
      intro d; constructor
      · rw [hRe,abs_lt]; have h:=hRalias d; constructor <;> linarith [h.1,h.2]
      · unfold k
        rw [actualHistAliasImag432 step.L step.hL p l d,abs_div,abs_of_pos hL]
        exact (div_le_self (abs_nonneg _) hL1).trans_lt
          ((Finset.single_le_sum (fun d _=>abs_nonneg _) (Finset.mem_univ d)).trans_lt
            (hSmall.trans (by linarith)))
    exact (actualOrdinaryBareUniformMetricEntryBounds432 J steps hA hJ κmin hmin hκ k hk F).2
  have hHR(F:HistTwo):‖H kR F‖≤M:=by
    have hm:=actualOrdinaryBareQuotientAliasMembership432 J steps hA hJ κmin hmin hκ
      step hOdd (fun i=>(p i).re) hp l
    exact (actualOrdinaryBareUniformMetricEntryBounds432 J steps hA hJ κmin hmin hκ kR hm.2 F).2
  have hterm(F:HistTwo):
      ‖histD1 (-k) F i*H k F*histD1 k F j-
        histD1 (-kR) F i*H kR F*histD1 kR F j‖≤
        (8*M+3*(8*M/w))*δ*g:=by
    let a:=histD1 (-k) F i
    let aR:=histD1 (-kR) F i
    let b:=histD1 k F j
    let bR:=histD1 kR F j
    have ha:=actualHistD1SlotDifference432 (-k) (-kR) F i (2*δ*s) (by positivity) hΔqstar
    have haR:=actualHistD1SlotBound432 (-kR) F i s hs.le hqstarR
    have hb:=actualHistD1SlotBound432 k F j (3*s) (by positivity) hq
    have hbD:=actualHistD1SlotDifference432 k kR F j (2*δ*s) (by positivity) hΔq
    change ‖a*H k F*b-aR*H kR F*bR‖≤_
    rw [show a*H k F*b-aR*H kR F*bR=
      (a-aR)*H k F*b+aR*(H k F-H kR F)*b+aR*H kR F*(b-bR) by ring]
    exact ((norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)).trans (by
      simp_rw [norm_mul]
      have hM:0≤M:=(norm_nonneg _).trans (hH F)
      have h1:=mul_le_mul (mul_le_mul ha (hH F) (norm_nonneg _) (by positivity)) hb (norm_nonneg _) (by positivity)
      have h2:=mul_le_mul (mul_le_mul haR (hHdiff F) (norm_nonneg _) hs.le) hb (norm_nonneg _) (by positivity)
      have h3:=mul_le_mul (mul_le_mul haR (hHR F) (norm_nonneg _) hs.le) hbD (norm_nonneg _) (by positivity)
      nlinarith [h1,h2,h3,hs2])
  rw [actualOrdinaryBareKEntrySix432,actualOrdinaryBareKEntrySix432,←Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun F _=>hterm F)).trans_eq (by
    unfold actualOrdinaryBareCurvatureEntryDiffConst432
    simp [actualHistTwoUniv432,Finset.sum_const,nsmul_eq_mul,M,w,δ,g]
    ring))

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryBareCurvatureRelativeEntry432
