import ActualOldOrdinaryGramAliasStripUpper432
import ActualOldOrdinaryGramAnalyticInverse432
import ActualOldOrdinaryCompressionDFTInverse432
/-! Actual physical Gram entry analytic via the exact finite
compressed Fourier similarity. The phase and inverse phase are
entire exponential factors (not complex adjoint). -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix Complex
open scoped BigOperators
set_option maxHeartbeats 1800000
theorem actualOldOrdinaryGramCompressionDFTAnalytic432(L:ℕ)(i j:ActualOldOrdinaryCompression432 L):
    Differentiable ℂ (fun p=>actualOldOrdinaryCompressionDFT432 L p i j) ∧
    Differentiable ℂ (fun p=>actualOldOrdinaryCompressionIDFT432 L p i j):=by
  cases i with
  | inl a=>
    cases j with
    | inl b=>
      by_cases h:a.val.2=b.val.2
      · simp only [actualOldOrdinaryCompressionDFT432,actualOldOrdinaryCompressionIDFT432,
          actualOldOrdinarySpinCellDFT432,actualOldOrdinarySpinCellIDFT432,if_pos h,
          actualOldOrdinaryCellDFT432,actualOldOrdinaryCellIDFT432]
        unfold actualAliasPhysicalPhase432 histAliasMomentum
        constructor <;> fun_prop (disch := simp [Complex.exp_ne_zero])
      · simp [actualOldOrdinaryCompressionDFT432,actualOldOrdinaryCompressionIDFT432,
          actualOldOrdinarySpinCellDFT432,actualOldOrdinarySpinCellIDFT432,h]
    | inr b=>constructor <;> exact differentiable_const _
  | inr a=>
    cases j with
    | inl b=>constructor <;> exact differentiable_const _
    | inr b=>constructor <;> exact differentiable_const _
theorem actualOldOrdinaryGramPhysicalAnalytic432(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep)
    (hodd:s.L%2=1)(S:Set HistMomentum)
    (hA:∀i j:ActualOldOrdinaryCompression432 s.L,DifferentiableOn ℂ
      (fun p=>actualOldOrdinaryHistoryGramAlias432 s tail p i j) S):
    ∀i j,DifferentiableOn ℂ (fun p=>actualOldOrdinaryHistoryCellGramLiteral432 s tail p i j) S:=by
  let A:=actualOldOrdinaryHistoryGramAlias432 s tail
  let V:=actualOldOrdinaryCompressionDFT432 s.L
  let Vi:=actualOldOrdinaryCompressionIDFT432 s.L
  have he(p:HistMomentum):actualOldOrdinaryHistoryCellGramLiteral432 s tail p=V p*A p*Vi p:=by
    have h:V p*Vi p=1:=(actualOldOrdinaryCompressionDFTInverse432 s.L s.hL p).2
    calc
      _=actualOldOrdinaryHistoryCellGramLiteral432 s tail p*(V p*Vi p):=by rw [h,mul_one]
      _=(actualOldOrdinaryHistoryCellGramLiteral432 s tail p*V p)*Vi p:=by rw [Matrix.mul_assoc]
      _=_:=by rw [actualOldOrdinaryHistoryGramAliasIntertwine432 s tail hodd p]
  have hV(i j):DifferentiableOn ℂ (fun p=>V p i j) S:=(actualOldOrdinaryGramCompressionDFTAnalytic432 s.L i j).1.differentiableOn
  have hVi(i j):DifferentiableOn ℂ (fun p=>Vi p i j) S:=(actualOldOrdinaryGramCompressionDFTAnalytic432 s.L i j).2.differentiableOn
  intro i j
  simp_rw [he,Matrix.mul_apply]
  fun_prop
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramCompressionDFTAnalytic432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramPhysicalAnalytic432
