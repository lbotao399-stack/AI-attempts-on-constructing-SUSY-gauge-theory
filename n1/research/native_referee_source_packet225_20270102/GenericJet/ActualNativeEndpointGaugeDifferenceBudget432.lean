import ActualNativeGaugeMassBudget432
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
variable {I J Read:Type}

def actualNativeGaugeMassCommonEnvelope432(A:ActualCountableColorPath I J Read)(P:ActualNativeCommonPathJetEnvelope432 A):ActualNativeCommonPathJetEnvelope432 A where
  e0:=actualNativeGaugeMassEnvelope432 A P.e0
  e1:=actualNativeGaugeMassEnvelope432 A P.e1
  e2:=actualNativeGaugeMassEnvelope432 A P.e2
  pos0 i j p c d:=Finset.sum_nonneg (fun a _=>Finset.sum_nonneg (fun b _=>P.pos0 i j p a b))
  pos1 i j p c d:=Finset.sum_nonneg (fun a _=>Finset.sum_nonneg (fun b _=>P.pos1 i j p a b))
  pos2 i j p c d:=Finset.sum_nonneg (fun a _=>Finset.sum_nonneg (fun b _=>P.pos2 i j p a b))

/-- Actual label-specific endpoint gauge reentry preserves the same
original countable path labels; the only common loss is the exact
finite color factor nine, no supremum over field-dependent row totals. -/
theorem actualNativeEndpointGaugeDifferenceBudget432(A:ActualCountableColorPath I J Read)
    (P:ActualNativeCommonPathJetEnvelope432 A)(raw flat gauged L R:∀i j,A.Path i j→ActualColorBlock)
    (ε:ℝ)(hε:0≤ε)(b:ℝ≥0∞)
    (hB:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A P.e1) b)
    (hSame:∀i j p,raw i j p-flat i j p=L i j p*gauged i j p*R i j p)
    (hL:∀i j p c d,‖L i j p c d‖≤1)(hR:∀i j p c d,‖R i j p c d‖≤1)
    (hG:∀i j p c d,‖gauged i j p c d‖≤ε*P.e1 i j p c d):
    ActualNativePathBudget432 (actualNativePathWithCoeff432 A (fun i j p=>raw i j p-flat i j p)) (ENNReal.ofReal ε*(9*b)):=by
  apply actualNativeCommonLabelDifferenceBudget432 A (actualNativeGaugeMassCommonEnvelope432 A P) raw flat ε hε (9*b)
  · exact actualNativeGaugeMassBudget432 A P.e1 P.pos1 b hB
  · intro i j p c d
    rw [hSame i j p]
    exact actualNativeEndpointGaugeMassEntry432 (L i j p) (R i j p) (gauged i j p) (P.e1 i j p) ε hε (P.pos1 i j p) (hL i j p) (hR i j p) (hG i j p) c d
#print axioms actualNativeEndpointGaugeDifferenceBudget432
end
end Step17Source.Occupied.Marked
