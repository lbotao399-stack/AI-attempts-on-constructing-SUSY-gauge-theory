import ActualNativePathCommonJetEnvelope432
namespace Step17Source.Occupied.Marked
open scoped BigOperators ENNReal
noncomputable section
theorem actualNativePositiveFiniteTsumFubini432 {I P:Type}[Fintype I]
    (g:I→P→ℝ)(hg:∀i p,0≤g i p):
    (∑'i:I,∑'p:P,ENNReal.ofReal (g i p))=
      ∑'p:P,ENNReal.ofReal (∑i:I,g i p):=by
  rw [ENNReal.tsum_comm]
  simp only [tsum_fintype]
  apply tsum_congr
  intro p
  exact (ENNReal.ofReal_sum_of_nonneg (fun i _=>hg i p)).symm
theorem actualNativeWeightedWordTsumScalarBound432{I P:Type}
    (g h:I→P→ℝ)(C:ℝ)(hC:0≤C)(hg:∀i p,0≤g i p)(hh:∀i p,0≤h i p)
    (hprice:∀i p,g i p≤C*h i p):
    (∑'i:I,∑'p:P,ENNReal.ofReal (g i p))≤ENNReal.ofReal C*(∑'i:I,∑'p:P,ENNReal.ofReal (h i p)):=by
  calc
    _≤∑'i:I,∑'p:P,ENNReal.ofReal (C*h i p):=ENNReal.tsum_le_tsum (fun i=>ENNReal.tsum_le_tsum (fun p=>ENNReal.ofReal_le_ofReal (hprice i p)))
    _=_:=by
      simp_rw [ENNReal.ofReal_mul hC,ENNReal.tsum_mul_left]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativePositiveFiniteTsumFubini432
#print axioms Step17Source.Occupied.Marked.actualNativeWeightedWordTsumScalarBound432
