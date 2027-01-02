import ActualNativeCommonFieldLabelSlope432
import ActualNativeCommonFieldJetAddScale432
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
variable {I J Read X:Type}[NormedAddCommGroup X][NormedSpace ℝ X]

/-- Pay complete same-label coefficient differences using their
common positive label prices. Each path may use its own actual local
extension; only one common numeric size bound is needed. No sum of a
field-dependent row supremum is taken. -/
theorem actualNativeCommonLabelDifferenceBudget432(A:ActualCountableColorPath I J Read)
    (P:ActualNativeCommonPathJetEnvelope432 A)(f g:∀i j,A.Path i j→ActualColorBlock)
    (ε:ℝ)(hε:0≤ε)(b:ℝ≥0∞)
    (hB:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A P.e1) b)
    (h:∀i j p c d,‖(f i j p-g i j p) c d‖≤ε*P.e1 i j p c d):
    ActualNativePathBudget432 (actualNativePathWithCoeff432 A (fun i j p=>f i j p-g i j p)) (ENNReal.ofReal ε*b):=by
  have hEntry(i:I×Fin 3)(j:J×Fin 3):actualOldNativeColorPathMatrixPrice432 (actualNativePathWithCoeff432 A (fun i j p=>f i j p-g i j p)) i j≤
      ENNReal.ofReal ε*actualOldNativeColorPathMatrixPrice432 (actualNativePathEnvelopePriceBank432 A P.e1) i j:=by
    rcases i with ⟨i,c⟩;rcases j with ⟨j,d⟩
    unfold actualOldNativeColorPathMatrixPrice432 actualOldNativeColorPathEntryPrice432
      actualNativePathEnvelopePriceBank432 actualNativePathWithCoeff432 actualNativeEnvelopeComplex432
    simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (P.pos1 _ _ _ _ _)]
    rw [←ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro p
    rw [←ENNReal.ofReal_mul hε]
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_mul_of_nonneg_left (h i j p c d) (A.weight_nonneg i j p)).trans_eq (by ring)
  constructor
  · intro i
    unfold actualOldNativeColorPathRowPrice432
    calc
      _≤∑'j:J×Fin 3,ENNReal.ofReal ε*actualOldNativeColorPathMatrixPrice432 (actualNativePathEnvelopePriceBank432 A P.e1) i j:=ENNReal.tsum_le_tsum (hEntry i)
      _=ENNReal.ofReal ε*actualOldNativeColorPathRowPrice432 (actualNativePathEnvelopePriceBank432 A P.e1) i:=ENNReal.tsum_mul_left
      _≤_:=mul_le_mul_left' (hB.1 i) _
  · intro j
    unfold actualOldNativeColorPathColPrice432
    calc
      _≤∑'i:I×Fin 3,ENNReal.ofReal ε*actualOldNativeColorPathMatrixPrice432 (actualNativePathEnvelopePriceBank432 A P.e1) i j:=ENNReal.tsum_le_tsum (fun i=>hEntry i j)
      _=ENNReal.ofReal ε*actualOldNativeColorPathColPrice432 (actualNativePathEnvelopePriceBank432 A P.e1) j:=ENNReal.tsum_mul_left
      _≤_:=mul_le_mul_left' (hB.2 j) _

/-- Same-label path-wise actual weak extensions x,y, with a common
convex chart and numerical size. The path-dependent choice is legal
because a fixed positive envelope was established beforehand. -/
theorem actualNativeCommonLocalExtensionDifferenceBudget432(A:ActualCountableColorPath I J Read)
    (F:ActualNativePathField432 A X)(P:ActualNativeCommonPathJetEnvelope432 A)(s:Set X)(hs:Convex ℝ s)
    (hF:ActualNativeCommonFieldJetBound432 A F P s)
    (x y:∀i j,A.Path i j→X)(hx:∀i j p,x i j p∈s)(hy:∀i j p,y i j p∈s)
    (ε:ℝ)(hε:0≤ε)(hSize:∀i j p,‖y i j p-x i j p‖≤ε)(b:ℝ≥0∞)
    (hB:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A P.e1) b):
    ActualNativePathBudget432 (actualNativePathWithCoeff432 A (fun i j p=>F i j p (y i j p)-F i j p (x i j p))) (ENNReal.ofReal ε*b):=by
  apply actualNativeCommonLabelDifferenceBudget432 A P _ _ ε hε b hB
  intro i j p c d
  change ‖F i j p (y i j p) c d-F i j p (x i j p) c d‖≤ε*P.e1 i j p c d
  exact (actualNativeCommonFieldLabelSlope432 A F P s hs hF i j p c d (x i j p) (y i j p) (hx i j p) (hy i j p)).trans
    ((mul_le_mul_of_nonneg_left (hSize i j p) (P.pos1 i j p c d)).trans_eq (mul_comm _ _))
#print axioms actualNativeCommonLabelDifferenceBudget432
#print axioms actualNativeCommonLocalExtensionDifferenceBudget432
end
end Step17Source.Occupied.Marked
