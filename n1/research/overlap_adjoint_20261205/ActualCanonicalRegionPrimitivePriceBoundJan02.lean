import ActualCorrectedRegionWordPriceJan02
import ActualOldDressedDuhamelMonomial432

/-! Exact original finite picked regional word price from
the four actual primitive path envelopes. Same original
numbered steps, actual 0/±1 CAR branch, one factorial per
ad, two independent ordered simplexes (rotation and number
tail) and original conjugation at time one. Source-only. -/
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open scoped BigOperators Matrix
noncomputable section
variable {F Read:Type}[Fintype F][DecidableEq F][LinearOrder F]
variable (A A0:PathMatrix F F)(shape:∀i j,A.Path i j≃A0.Path i j)
variable (J:Matrix F F ℂ)
variable (p1:ActualOriginalPathPriceJan02 A)(p0:ActualOriginalPathPriceJan02 A0)
variable (h1:∀i j p,‖A.coef i j p‖≤p1 i j p)
variable (h0:∀i j p,‖A0.coef i j p‖≤p0 i j p)

/-- Actual canonical pair is a Kronecker opposite-sign
pairing, so the selected original ad branch norm is ≤1.
This is per literal branch, not the sum of two branches. -/
theorem actualCanonicalPairNormJan02(a b:SignedSlot F):
    ‖actualCARPairing a b‖≤(1:ℝ):=by
  classical
  unfold actualCARPairing
  split <;> simp_all

theorem actualCanonicalBareStepPriceJan02(out input:SignedSlot F)(p:ActualOldSameBareAdStep432 A):
    ‖actualOldSameBareAdStepCoeff432 J out input p‖≤actualBareQuadPriceJan02 A J p1 p.quad:=by
  classical
  unfold actualOldSameBareAdStepCoeff432
  dsimp
  let q:=actualOldSameBareQuadSlots432 p.quad
  have hq:=actualBareQuadPriceBoundJan02 A J p1 h1 p.quad
  have hp:0≤actualBareQuadPriceJan02 A J p1 p.quad:=(norm_nonneg _).trans hq
  split
  · rw [norm_mul]
    have hcar:‖-(actualCARPairing q.1 input)*(if out=q.2 then 1 else 0)‖≤(1:ℝ):=by
      split <;> simp [actualCanonicalPairNormJan02]
    exact (mul_le_mul hq hcar (norm_nonneg _) hp).trans (by simp)
  · rw [norm_mul]
    have hcar:‖actualCARPairing q.2 input*(if out=q.1 then 1 else 0)‖≤(1:ℝ):=by
      split <;> simp [actualCanonicalPairNormJan02]
    exact (mul_le_mul hq hcar (norm_nonneg _) hp).trans (by simp)

theorem actualCanonicalNumberStepPriceJan02(out input:SignedSlot F)(p:ActualOldNumberAdStep432 A):
    ‖actualOldNumberAdStepCoeff432 out input p‖≤actualNumberQuadPriceJan02 A p1 p.quad:=by
  classical
  unfold actualOldNumberAdStepCoeff432
  dsimp
  let q:=p.quad.slots
  have hq:=actualNumberQuadPriceBoundJan02 A p1 h1 p.quad
  have hp:0≤actualNumberQuadPriceJan02 A p1 p.quad:=(norm_nonneg _).trans hq
  split
  · rw [norm_mul]
    have hcar:‖-(actualCARPairing q.1 input)*(if out=q.2 then 1 else 0)‖≤(1:ℝ):=by
      split <;> simp [actualCanonicalPairNormJan02]
    exact (mul_le_mul hq hcar (norm_nonneg _) hp).trans (by simp)
  · rw [norm_mul]
    have hcar:‖actualCARPairing q.2 input*(if out=q.1 then 1 else 0)‖≤(1:ℝ):=by
      split <;> simp [actualCanonicalPairNormJan02]
    exact (mul_le_mul hq hcar (norm_nonneg _) hp).trans (by simp)

theorem actualCanonicalBareAdOnePriceJan02(out input:SignedSlot F)(p:ActualOldSameBareAdExpPath432 A):
    ‖actualOldSameBareAdExpCoeff432 J out input p 1‖≤actualBareAdPriceJan02 A J p1 p:=by
  classical
  have hp:∀i:Fin p.degree,0≤actualBareQuadPriceJan02 A J p1 (p.steps i).quad:=
    fun i=>(norm_nonneg _).trans (actualBareQuadPriceBoundJan02 A J p1 h1 (p.steps i).quad)
  have hprod:=Finset.prod_le_prod (s:=Finset.univ)
    (fun i _=>norm_nonneg (actualOldSameBareAdStepCoeff432 J (p.slots i.castSucc) (p.slots i.succ) (p.steps i)))
    (fun i _=>actualCanonicalBareStepPriceJan02 A J p1 h1 _ _ (p.steps i))
  unfold actualOldSameBareAdExpCoeff432 actualBareAdPriceJan02
  split
  · simp only [ofReal_one,one_pow,norm_mul,norm_div,norm_one,norm_natCast,norm_prod] at *
    rw [div_mul_eq_mul_div,one_mul]
    exact div_le_div_of_nonneg_right hprod (by positivity)
  · rw [norm_zero]
    exact div_nonneg (Finset.prod_nonneg (fun i _=>hp i)) (by positivity)

theorem actualCanonicalNumberAdOnePriceJan02(out input:SignedSlot F)(p:ActualOldNumberAdExpPath432 A):
    ‖actualOldNumberAdExpCoeff432 out input p 1‖≤actualNumberAdPriceJan02 A p1 p:=by
  classical
  have hp:∀i:Fin p.degree,0≤actualNumberQuadPriceJan02 A p1 (p.steps i).quad:=
    fun i=>(norm_nonneg _).trans (actualNumberQuadPriceBoundJan02 A p1 h1 (p.steps i).quad)
  have hprod:=Finset.prod_le_prod (s:=Finset.univ)
    (fun i _=>norm_nonneg (actualOldNumberAdStepCoeff432 (p.slots i.castSucc) (p.slots i.succ) (p.steps i)))
    (fun i _=>actualCanonicalNumberStepPriceJan02 A p1 h1 _ _ (p.steps i))
  unfold actualOldNumberAdExpCoeff432 actualNumberAdPriceJan02
  split
  · simp only [ofReal_one,one_pow,norm_mul,norm_div,norm_one,norm_natCast,norm_prod] at *
    rw [div_mul_eq_mul_div,one_mul]
    exact div_le_div_of_nonneg_right hprod (by positivity)
  · rw [norm_zero]
    exact div_nonneg (Finset.prod_nonneg (fun i _=>hp i)) (by positivity)

theorem actualCanonicalBareDuhamelOnePriceJan02(p:ActualOldSameBareDuhamelPath432 A):
    ‖actualOldSameBareDuhamelCoeff432 A A0 shape J p 1‖≤
      actualBareDuhamelPriceJan02 A J A0 shape p1 p0 p:=by
  let q:=actualOldSameBareQuadSlots432 p.delta
  have hd:=actualBareDeltaPriceBoundJan02 A J A0 shape p1 p0 h1 h0 p.delta
  have hl:=actualCanonicalBareAdOnePriceJan02 A J p1 h1 p.outL q.1 p.adL
  have hr:=actualCanonicalBareAdOnePriceJan02 A J p1 h1 p.outR q.2 p.adR
  unfold actualOldSameBareDuhamelCoeff432 actualBareDuhamelPriceJan02
  dsimp
  simp only [norm_mul]
  exact mul_le_mul (mul_le_mul hd hl (norm_nonneg _) ((norm_nonneg _).trans hd)) hr
    (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans hd) ((norm_nonneg _).trans hl))

theorem actualCanonicalNumberDuhamelOnePriceJan02(p:ActualOldNumberDuhamelPath432 A):
    ‖actualOldNumberDuhamelCoeff432 shape p 1‖≤
      actualNumberDuhamelPriceJan02 A A0 shape p1 p0 p:=by
  let q:=p.delta.slots
  have hd:=actualNumberDeltaPriceBoundJan02 A A0 shape p1 p0 h1 h0 p.delta
  have hl:=actualCanonicalNumberAdOnePriceJan02 A p1 h1 p.outL q.1 p.adL
  have hr:=actualCanonicalNumberAdOnePriceJan02 A p1 h1 p.outR q.2 p.adR
  unfold actualOldNumberDuhamelCoeff432 actualNumberDuhamelPriceJan02
  dsimp
  simp only [norm_mul]
  exact mul_le_mul (mul_le_mul hd hl (norm_nonneg _) ((norm_nonneg _).trans hd)) hr
    (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans hd) ((norm_nonneg _).trans hl))

/-- Ordered list of literal physical monomial factors,
retaining multiplicities and both independent denominators. -/
theorem actualCanonicalListNormPriceJan02{P:Type}(L:List P)(f:P→ℂ)(g:P→ℝ)
    (h:∀p,‖f p‖≤g p):
    ‖(L.map f).prod‖≤(L.map g).prod:=by
  induction L with
  | nil=>simp
  | cons p L ih=>
    simp only [List.map_cons,List.prod_cons,norm_mul]
    exact mul_le_mul (h p) ih (norm_nonneg _) ((norm_nonneg _).trans (h p))

theorem actualCanonicalBareWordPriceJan02(L:List (ActualOldSameBareDuhamelPath432 A)):
    ‖actualRotationSimplex (L.map (actualOldSameBareDuhamelCoeff432 A A0 shape J)) 1‖≤
      actualBareWordPriceJan02 A J A0 shape p1 p0 L:=by
  rw [actualBareRegionalSimplexExactJan02]
  unfold actualOldDuhamelMonomialSimplex432 actualBareWordPriceJan02
  simp only [List.map_map,Function.comp_apply,norm_div,norm_mul,ofReal_one,one_pow,mul_one,norm_natCast]
  exact div_le_div_of_nonneg_right
    (actualCanonicalListNormPriceJan02 L _ _ (actualCanonicalBareDuhamelOnePriceJan02 A A0 shape J p1 p0 h1 h0))
    (by positivity)

theorem actualCanonicalNumberWordPriceJan02(L:List (ActualOldNumberDuhamelPath432 A)):
    ‖actualRotationSimplex (L.map (actualOldNumberDuhamelCoeff432 shape)) 1‖≤
      actualNumberWordPriceJan02 A A0 shape p1 p0 L:=by
  rw [actualNumberRegionalSimplexExactJan02]
  unfold actualOldDuhamelMonomialSimplex432 actualNumberWordPriceJan02
  simp only [List.map_map,Function.comp_apply,norm_div,norm_mul,ofReal_one,one_pow,mul_one,norm_natCast]
  exact div_le_div_of_nonneg_right
    (actualCanonicalListNormPriceJan02 L _ _ (actualCanonicalNumberDuhamelOnePriceJan02 A A0 shape p1 p0 h1 h0))
    (by positivity)

variable (R:ActualOldSelectedDuhamelRegion432 F Read)
variable (s1:ActualOriginalPathPriceJan02 R.newest)(s0:ActualOriginalPathPriceJan02 R.older)
variable (hs1:∀i j p,‖R.newest.coef i j p‖≤s1 i j p)
variable (hs0:∀i j p,‖R.older.coef i j p‖≤s0 i j p)
variable (r1:ActualPathReadRegistry432 A Read)(r0:ActualPathReadRegistry432 A0 Read)

/-- Exact all-selected comparison word, including whole P4
zero, one conjugation factor per original ordered letter,
and the independent right number-tail simplex. -/
theorem actualCanonicalDressedRegionWordPriceBoundJan02
    (p:ActualOldDressedRegionChoice432 R J A):
    ‖(actualOldDressedRegionWord432 shape r1 r0 R J p).term.1‖≤
      actualDressedRegionWordPriceJan02 A J A0 shape p1 p0 R s1 s0 p:=by
  classical
  let L:=R.terms.get p.rotationIndex
  let u:=actualOldRotationChosenReadWord432 R J p.rotationIndex
  have hb:=actualCanonicalBareWordPriceJan02 R.newest R.older R.samePath J s1 s0 hs1 hs0 L
  have hu:‖u.term.1‖≤actualBareWordPriceJan02 R.newest J R.older R.samePath s1 s0 L:=by
    unfold u actualOldRotationChosenReadWord432 actualOldSameBareDuhamelTerm432
    dsimp
    split
    · exact hb
    · rw [norm_zero]
      exact (norm_nonneg _).trans hb
  have hc:=Finset.prod_le_prod (s:=Finset.univ)
    (fun i _=>norm_nonneg (actualOldNumberAdExpCoeff432 (p.conjugation i).1 (u.term.2.get i)
      (p.conjugation i).2 1))
    (fun i _=>actualCanonicalNumberAdOnePriceJan02 A p1 h1 _ _ (p.conjugation i).2)
  have ht:=actualCanonicalNumberWordPriceJan02 A A0 shape p1 p0 h1 h0 p.numberTail
  unfold actualOldDressedRegionWord432 actualOldDuhamelReadWordJoin432
    actualOldConjugatedRotationWord432 actualOldNumberDuhamelWord432 actualDressedRegionWordPriceJan02
  dsimp
  simp only [norm_mul,norm_prod]
  exact mul_le_mul (mul_le_mul hu hc (Finset.prod_nonneg (fun _ _=>norm_nonneg _)) ((norm_nonneg _).trans hu))
    ht (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans hu)
      ((Finset.prod_nonneg (fun _ _=>norm_nonneg _)).trans hc))

end
end Step17Source.Occupied.Marked
