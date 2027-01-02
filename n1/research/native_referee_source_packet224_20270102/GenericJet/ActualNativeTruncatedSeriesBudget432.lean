import ActualNativePathCommonJetSeries432
import ActualOldNativeBareSignGroupedSeriesRows432
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
variable {I J Read:Type}

def actualNativePathZeroCommonEnvelope432:
    ActualNativeCommonPathJetEnvelope432 (ActualCountableColorPath.zero:ActualCountableColorPath I J Read) where
  e0 _ _ p:=p.elim
  e1 _ _ p:=p.elim
  e2 _ _ p:=p.elim
  pos0 _ _ p:=p.elim
  pos1 _ _ p:=p.elim
  pos2 _ _ p:=p.elim

theorem actualNativePathZeroAnyEnvelopeBudget432(f:∀i j,(ActualCountableColorPath.zero:ActualCountableColorPath I J Read).Path i j→ActualNativeRealColorEnvelope432):
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 ActualCountableColorPath.zero f) 0:=by
  have h:actualNativePathEnvelopePriceBank432 (ActualCountableColorPath.zero:ActualCountableColorPath I J Read) f=ActualCountableColorPath.zero:=by
    unfold actualNativePathEnvelopePriceBank432 actualNativePathWithCoeff432 ActualCountableColorPath.zero
    congr 1
    funext i j p
    exact p.elim
  rw [h]
  exact ⟨fun i=>le_of_eq (actualOldNativeColorPathZeroRowPrice432 i),fun j=>le_of_eq (actualOldNativeColorPathZeroColPrice432 j)⟩

/-- A truncated source family keeps the complete countable label,
including the original Empty path bank for all absent remainder indices. -/
theorem actualNativeTruncatedSeriesBudget432(A:ℕ→ActualCountableColorPath I J Read)
    (c:ℕ→ℂ)(f:∀r i j,(A r).Path i j→ActualNativeRealColorEnvelope432)(k:ℕ)(B:ℕ→ℝ≥0∞)
    (hc:∀r,‖c r‖≤1)
    (hf:∀r,ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 (A r) (f r)) (if r<k then B r else 0)):
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 (ActualCountableColorPath.series c A)
      (fun i j p=>‖c p.1‖ • f p.1 i j p.2)) (∑r∈Finset.range k,B r):=by
  rw [actualNativePathSeriesCommonPriceBank432]
  have hcoef(r:ℕ):ENNReal.ofReal ‖(‖c r‖:ℂ)‖≤1:=by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (hc r)
  have hsum:(∑'r:ℕ,if r<k then B r else 0)=(∑r∈Finset.range k,B r):=by
    rw [tsum_eq_sum (s:=Finset.range k)]
    · apply Finset.sum_congr rfl
      intro r hr;rw [if_pos (Finset.mem_range.mp hr)]
    · intro r hr; exact if_neg (fun h=>hr (Finset.mem_range.mpr h))
  constructor
  · intro i
    rw [actualOldNativeColorPathSeriesRowPrice432,←hsum]
    apply ENNReal.tsum_le_tsum
    intro r
    exact (mul_le_mul' (hcoef r) ((hf r).1 i)).trans_eq (one_mul _)
  · intro j
    rw [actualOldNativeColorPathSeriesColPrice432,←hsum]
    apply ENNReal.tsum_le_tsum
    intro r
    exact (mul_le_mul' (hcoef r) ((hf r).2 j)).trans_eq (one_mul _)
#print axioms actualNativePathZeroAnyEnvelopeBudget432
#print axioms actualNativeTruncatedSeriesBudget432
end
end Step17Source.Occupied.Marked
