import ActualNativeWeightedShortLongBudget432
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix ENNReal
open Set
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
variable {I J Read X:Type}[NormedAddCommGroup X][NormedSpace ℝ X]

/-- The mask depends only on literal label geometry. A forbidden
coefficient is zero on the entire parameter space, not just at the
evaluation point. All occurrences are retained. -/
def actualNativeStructuralMaskedEnvelope432(A:ActualCountableColorPath I J Read)
    (P:ActualNativeCommonPathJetEnvelope432 A)(ok:∀i j,A.Path i j→Prop)
    [∀i j p,Decidable (ok i j p)]:ActualNativeCommonPathJetEnvelope432 A where
  e0 i j p:=if ok i j p then P.e0 i j p else 0
  e1 i j p:=if ok i j p then P.e1 i j p else 0
  e2 i j p:=if ok i j p then P.e2 i j p else 0
  pos0 i j p c d:=by split <;> simp [P.pos0]
  pos1 i j p c d:=by split <;> simp [P.pos1]
  pos2 i j p c d:=by split <;> simp [P.pos2]

theorem actualNativeStructuralMaskFieldBound432(A:ActualCountableColorPath I J Read)
    (f:ActualNativePathField432 A X)(P:ActualNativeCommonPathJetEnvelope432 A)(s:Set X)
    (hf:ActualNativeCommonFieldJetBound432 A f P s)(ok:∀i j,A.Path i j→Prop)
    [∀i j p,Decidable (ok i j p)](hzero:∀i j p,¬ok i j p→∀v:X,f i j p v=0):
    ActualNativeCommonFieldJetBound432 A f (actualNativeStructuralMaskedEnvelope432 A P ok) s:=by
  constructor
  · exact hf.smooth
  · intro i j p c d x hx
    by_cases h:ok i j p
    · simpa [actualNativeStructuralMaskedEnvelope432,h] using hf.value i j p c d x hx
    · simp [actualNativeStructuralMaskedEnvelope432,h,hzero i j p h x]
  · intro i j p c d x hx u hu
    by_cases h:ok i j p
    · simpa [actualNativeStructuralMaskedEnvelope432,h] using hf.first i j p c d x hx u hu
    · have he:(fun t:ℝ=>f i j p (x+t•u) c d)=(fun _=>0):=by funext t;simp [hzero i j p h]
      rw [he]
      simp [actualNativeStructuralMaskedEnvelope432,h]
  · intro i j p c d x hx u hu
    by_cases h:ok i j p
    · simpa [actualNativeStructuralMaskedEnvelope432,h] using hf.second i j p c d x hx u hu
    · have he:(fun t:ℝ=>f i j p (x+t•u) c d)=(fun _=>0):=by funext t;simp [hzero i j p h]
      rw [he]
      simp [actualNativeStructuralMaskedEnvelope432,h,iteratedDeriv_const]

theorem actualNativeEnvelopePriceMono432(A:ActualCountableColorPath I J Read)
    (P Q:∀i j,A.Path i j→ActualNativeRealColorEnvelope432)
    (hP:∀i j p c d,0≤P i j p c d)(hQ:∀i j p c d,P i j p c d≤Q i j p c d)(b:ℝ≥0∞)
    (hB:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A Q) b):
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A P) b:=by
  have hEntry(i:I×Fin 3)(j:J×Fin 3):actualOldNativeColorPathMatrixPrice432 (actualNativePathEnvelopePriceBank432 A P) i j≤
      actualOldNativeColorPathMatrixPrice432 (actualNativePathEnvelopePriceBank432 A Q) i j:=by
    rcases i with ⟨i,c⟩;rcases j with ⟨j,d⟩
    unfold actualOldNativeColorPathMatrixPrice432 actualOldNativeColorPathEntryPrice432
      actualNativePathEnvelopePriceBank432 actualNativePathWithCoeff432 actualNativeEnvelopeComplex432
    apply ENNReal.tsum_le_tsum
    intro p
    simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hP _ _ _ _ _),
      abs_of_nonneg ((hP i j p c d).trans (hQ i j p c d))]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hQ i j p c d) (A.weight_nonneg i j p))
  exact ⟨fun i=>(ENNReal.tsum_le_tsum (hEntry i)).trans (hB.1 i),
    fun j=>(ENNReal.tsum_le_tsum (fun i=>hEntry i j)).trans (hB.2 j)⟩

theorem actualNativeStructuralMaskBudget432(A:ActualCountableColorPath I J Read)
    (P:ActualNativeCommonPathJetEnvelope432 A)(ok:∀i j,A.Path i j→Prop)
    [∀i j p,Decidable (ok i j p)](b0 b1 b2:ℝ≥0∞)
    (h0:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A P.e0) b0)
    (h1:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A P.e1) b1)
    (h2:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A P.e2) b2):
    let Q:=actualNativeStructuralMaskedEnvelope432 A P ok
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A Q.e0) b0∧
      ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A Q.e1) b1∧
      ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A Q.e2) b2:=by
  let Q:=actualNativeStructuralMaskedEnvelope432 A P ok
  exact ⟨actualNativeEnvelopePriceMono432 A Q.e0 P.e0 Q.pos0 (by intro i j p c d;by_cases h:ok i j p <;> simp [Q,actualNativeStructuralMaskedEnvelope432,h,P.pos0]) b0 h0,
    actualNativeEnvelopePriceMono432 A Q.e1 P.e1 Q.pos1 (by intro i j p c d;by_cases h:ok i j p <;> simp [Q,actualNativeStructuralMaskedEnvelope432,h,P.pos1]) b1 h1,
    actualNativeEnvelopePriceMono432 A Q.e2 P.e2 Q.pos2 (by intro i j p c d;by_cases h:ok i j p <;> simp [Q,actualNativeStructuralMaskedEnvelope432,h,P.pos2]) b2 h2⟩
#print axioms actualNativeStructuralMaskFieldBound432
#print axioms actualNativeStructuralMaskBudget432
end
end Step17Source.Occupied.Marked
