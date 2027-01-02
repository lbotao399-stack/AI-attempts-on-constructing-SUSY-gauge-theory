import ActualNativeResidualFullMaskedCommonBudget432
import ActualNativePathFieldEvaluation432
namespace Step17Source.Occupied.Marked
open scoped Matrix BigOperators ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 500000
variable {I J Read X:Type}[NormedAddCommGroup X][NormedSpace ℝ X]

theorem actualNativePathFieldAtReferenceCoeff432(A:ActualCountableColorPath I J Read)
    (f:ActualNativePathField432 A X)(x:X)(h:actualNativePathFieldAt432 A f x=A):
    (fun i j p=>f i j p x)=A.coeff:=by
  cases A
  simpa [actualNativePathFieldAt432,actualNativePathWithCoeff432] using h

/-- Price the actual observed reference coefficient using its same
common value envelope, at the original labels and strengthened weight. -/
theorem actualNativeObservedFieldValueBudget432(A:ActualCountableColorPath I J Read)
    (f:ActualNativePathField432 A X)(P:ActualNativeCommonPathJetEnvelope432 A)(s:Set X)
    (hJ:ActualNativeCommonFieldJetBound432 A f P s)(x:X)(hx:x∈s)
    (hRef:actualNativePathFieldAt432 A f x=A)
    (ℓ:∀i j,A.Path i j→ℝ)(ν:ℝ)(b:ActualNativeJetTriple432)
    (hb:ActualNativePathJetBudgetTriple432 (actualNativeStrengthenedWeight432 A ℓ ν)
      (actualNativeStrengthenedCommonEnvelope432 A P ℓ ν) b):
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 (actualNativeStrengthenedWeight432 A ℓ ν)
      (fun i j p c d=>‖A.coeff i j p c d‖)) b.1:=by
  apply actualNativeEnvelopePriceMono432 (actualNativeStrengthenedWeight432 A ℓ ν) _ (actualNativeStrengthenedCommonEnvelope432 A P ℓ ν).e0 (fun _ _ _ _ _=>norm_nonneg _) _ _ hb.value
  intro i j p c d
  have h:=actualNativePathFieldAtReferenceCoeff432 A f x hRef
  have he: f i j p x = A.coeff i j p := congrFun (congrFun (congrFun h i) j) p
  rw [←he]
  exact hJ.value i j p c d x hx
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativePathFieldAtReferenceCoeff432
#print axioms Step17Source.Occupied.Marked.actualNativeObservedFieldValueBudget432
