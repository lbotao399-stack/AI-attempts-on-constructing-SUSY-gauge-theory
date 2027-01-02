import ActualNativePathCommonJetPower432

namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
variable {I J Read:Type}

/-- The common series envelope keeps the original length tag and the
complete original occurrence label. A scalar bound changes only the
coefficient, never the path geometry or physical weight. -/
def actualNativePathSeriesCommonEnvelope432 (A:ℕ→ActualCountableColorPath I J Read)
    (c:ℕ→ℂ)(E:∀n,ActualNativeCommonPathJetEnvelope432 (A n)):
    ActualNativeCommonPathJetEnvelope432 (ActualCountableColorPath.series c A) where
  e0 i j p:=‖c p.1‖ • (E p.1).e0 i j p.2
  e1 i j p:=‖c p.1‖ • (E p.1).e1 i j p.2
  e2 i j p:=‖c p.1‖ • (E p.1).e2 i j p.2
  pos0 i j p a b:=mul_nonneg (norm_nonneg _) ((E p.1).pos0 _ _ _ _ _)
  pos1 i j p a b:=mul_nonneg (norm_nonneg _) ((E p.1).pos1 _ _ _ _ _)
  pos2 i j p a b:=mul_nonneg (norm_nonneg _) ((E p.1).pos2 _ _ _ _ _)

theorem actualNativePathSeriesCommonPriceBank432(A:ℕ→ActualCountableColorPath I J Read)
    (c:ℕ→ℂ)(f:∀n i j,(A n).Path i j→ActualNativeRealColorEnvelope432):
    actualNativePathEnvelopePriceBank432 (ActualCountableColorPath.series c A)
      (fun i j p=>‖c p.1‖ • f p.1 i j p.2)=
    ActualCountableColorPath.series (fun k=>(‖c k‖:ℂ))
      (fun k=>actualNativePathEnvelopePriceBank432 (A k) (f k)):=by
  unfold actualNativePathEnvelopePriceBank432
  have h : (fun (i:I)(j:J)(p:(ActualCountableColorPath.series c A).Path i j)=>
      actualNativeEnvelopeComplex432 (‖c p.1‖ • f p.1 i j p.2))=
      (fun i j p=>(‖c p.1‖:ℂ) • actualNativeEnvelopeComplex432 (f p.1 i j p.2)):=by
    funext i j p
    ext a b
    simp [actualNativeEnvelopeComplex432,Matrix.smul_apply,smul_eq_mul]
  rw [h]
  rfl

theorem actualNativePathHalfGeometric432:(∑'k:ℕ,(1/2:ℝ≥0∞)^k)=2:=by
  rw [ENNReal.tsum_geometric]
  rw [show (1/2:ℝ≥0∞)=ENNReal.ofReal (1/2:ℝ) by rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2)];norm_num]
  rw [←ENNReal.ofReal_one,←ENNReal.ofReal_sub 1 (by norm_num : (0:ℝ)≤1/2)]
  rw [←ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<1-1/2)]
  norm_num [ENNReal.ofReal_div_of_pos]

theorem actualNativePathSeriesCommonBudget432(A:ℕ→ActualCountableColorPath I J Read)
    (c:ℕ→ℂ)(f:∀n i j,(A n).Path i j→ActualNativeRealColorEnvelope432)(D:ℝ≥0∞)
    (hc:∀k,‖c k‖≤1)
    (hf:∀k,ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 (A k) (f k)) (D*(1/2:ℝ≥0∞)^k)):
    ActualNativePathBudget432
      (actualNativePathEnvelopePriceBank432 (ActualCountableColorPath.series c A)
        (fun i j p=>‖c p.1‖ • f p.1 i j p.2)) (2*D):=by
  rw [actualNativePathSeriesCommonPriceBank432]
  have hcoef(k:ℕ):ENNReal.ofReal ‖(‖c k‖:ℂ)‖≤1:=by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (hc k)
  constructor
  · intro i
    rw [actualOldNativeColorPathSeriesRowPrice432]
    calc
      _≤∑'k:ℕ,D*(1/2:ℝ≥0∞)^k:=by
        apply ENNReal.tsum_le_tsum
        intro k
        exact (mul_le_mul' (hcoef k) ((hf k).1 i)).trans_eq (one_mul _)
      _=2*D:=by rw [ENNReal.tsum_mul_left,actualNativePathHalfGeometric432,mul_comm]
  · intro j
    rw [actualOldNativeColorPathSeriesColPrice432]
    calc
      _≤∑'k:ℕ,D*(1/2:ℝ≥0∞)^k:=by
        apply ENNReal.tsum_le_tsum
        intro k
        exact (mul_le_mul' (hcoef k) ((hf k).2 j)).trans_eq (one_mul _)
      _=2*D:=by rw [ENNReal.tsum_mul_left,actualNativePathHalfGeometric432,mul_comm]

theorem actualNativePathBudgetMono432(A:ActualCountableColorPath I J Read)(a b:ℝ≥0∞)
    (ha:ActualNativePathBudget432 A a)(hab:a≤b):ActualNativePathBudget432 A b:=
  ⟨fun i=>(ha.1 i).trans hab,fun j=>(ha.2 j).trans hab⟩

/-- Complete derivative majorants of the original binomial bank. The
factor 2,8 and 8/64 estimates are intentionally coarse, but uniform
before the period and over the complete countable original labels. -/
theorem actualNativeQuarterBinomialCommonJetBudget432[DecidableEq I]
    (A:ActualCountableColorPath I I Read)(E:ActualNativeCommonPathJetEnvelope432 A)(b c:ℝ≥0∞)
    (h0:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A E.e0) (1/4))
    (h1:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A E.e1) b)
    (h2:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A E.e2) c):
    let V:=ActualCountableColorPath.series actualOldNativeBandBinomialCoefficient432 A.pow
    let C:=actualNativePathSeriesCommonEnvelope432 A.pow actualOldNativeBandBinomialCoefficient432
      (actualNativePathPowCommonJetEnvelope432 A E)
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 V C.e0) 2 ∧
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 V C.e1) (2*(4*b)) ∧
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 V C.e2) (2*(4*c+32*b^2)):=by
  dsimp only [actualNativePathSeriesCommonEnvelope432]
  have hpow:=actualNativePathCommonJetPowBudget432 A E (1/4) b c h0 h1 h2
  constructor
  · simpa using (actualNativePathSeriesCommonBudget432 A.pow actualOldNativeBandBinomialCoefficient432
      (fun k=>(actualNativePathPowCommonJetEnvelope432 A E k).e0) 1 actualOldNativeBandBinomialNorm432
      (fun k=>actualNativePathBudgetMono432 _ _ _ (hpow k).1 (by simpa using (actualNativeQuarterPathJetRecurrence432 b c k).1)))
  constructor
  · exact actualNativePathSeriesCommonBudget432 A.pow actualOldNativeBandBinomialCoefficient432
      (fun k=>(actualNativePathPowCommonJetEnvelope432 A E k).e1) (4*b) actualOldNativeBandBinomialNorm432
      (fun k=>actualNativePathBudgetMono432 _ _ _ (hpow k).2.1 (actualNativeQuarterPathJetRecurrence432 b c k).2.1)
  · exact actualNativePathSeriesCommonBudget432 A.pow actualOldNativeBandBinomialCoefficient432
      (fun k=>(actualNativePathPowCommonJetEnvelope432 A E k).e2) (4*c+32*b^2) actualOldNativeBandBinomialNorm432
      (fun k=>actualNativePathBudgetMono432 _ _ _ (hpow k).2.2 (actualNativeQuarterPathJetRecurrence432 b c k).2.2)

#print axioms actualNativePathSeriesCommonBudget432
#print axioms actualNativeQuarterBinomialCommonJetBudget432
end
end Step17Source.Occupied.Marked
