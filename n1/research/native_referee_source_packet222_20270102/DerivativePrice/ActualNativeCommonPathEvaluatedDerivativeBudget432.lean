import ActualNativeCommonPathEntryDerivativePrice432
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix ENNReal Topology
open Set
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1500000
variable {I J Read X:Type}[NormedAddCommGroup X][NormedSpace ℝ X]

/-- Full row/column prices of the actually evaluated signed matrix and
its genuine nested Fréchet derivatives. All bounds are on the original
countable label fields, with common positive numerical majorants. -/
theorem actualNativeCommonPathEvaluatedDerivativeBudget432
    (A:ActualCountableColorPath I J Read)(F:ActualNativePathField432 A X)
    (E:ActualNativeCommonPathJetEnvelope432 A)(s:Set X)(hs:IsOpen s)(hc:IsPreconnected s)
    (x₀:X)(hx₀:x₀∈s)(hF:ActualNativeCommonFieldJetBound432 A F E s)
    (hW:∀i j p,1≤A.weight i j p)
    (B0 B1 B2:ℝ≥0∞)(hf0:B0≠⊤)(hf1:B1≠⊤)(hf2:B2≠⊤)
    (hP0:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A E.e0) B0)
    (hP1:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A E.e1) B1)
    (hP2:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A E.e2) B2)
    (x:X)(hx:x∈s):
    let f:=fun (i:I×Fin 3)(j:J×Fin 3)(y:X)=>∑'p:A.Path i.1 j.1,F i.1 j.1 p y i.2 j.2
    (∀i,∑'j,ENNReal.ofReal ‖f i j x‖≤B0) ∧
    (∀j,∑'i,ENNReal.ofReal ‖f i j x‖≤B0) ∧
    (∀i,∑'j,ENNReal.ofReal ‖fderiv ℝ (f i j) x‖≤B1) ∧
    (∀j,∑'i,ENNReal.ofReal ‖fderiv ℝ (f i j) x‖≤B1) ∧
    (∀i,∑'j,ENNReal.ofReal ‖fderiv ℝ (fderiv ℝ (f i j)) x‖≤2*B2) ∧
    (∀j,∑'i,ENNReal.ofReal ‖fderiv ℝ (fderiv ℝ (f i j)) x‖≤2*B2):=by
  let f:=fun (i:I×Fin 3)(j:J×Fin 3)(y:X)=>∑'p:A.Path i.1 j.1,F i.1 j.1 p y i.2 j.2
  have h(i:I×Fin 3)(j:J×Fin 3):=
    actualNativeCommonPathEntryDerivativePrice432 A F E s hs hc x₀ hx₀ hF hW B0 B1 B2 hf0 hf1 hf2 hP0 hP1 hP2 i.1 j.1 i.2 j.2 x hx
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i
    exact (ENNReal.tsum_le_tsum (fun j=>(h i j).1)).trans (hP0.1 i)
  · intro j
    exact (ENNReal.tsum_le_tsum (fun i=>(h i j).1)).trans (hP0.2 j)
  · intro i
    exact (ENNReal.tsum_le_tsum (fun j=>(h i j).2.1)).trans (hP1.1 i)
  · intro j
    exact (ENNReal.tsum_le_tsum (fun i=>(h i j).2.1)).trans (hP1.2 j)
  · intro i
    calc
      _≤∑'j:J×Fin 3,2*actualOldNativeColorPathMatrixPrice432 (actualNativePathEnvelopePriceBank432 A E.e2) i j:=ENNReal.tsum_le_tsum (fun j=>(h i j).2.2)
      _=2*actualOldNativeColorPathRowPrice432 (actualNativePathEnvelopePriceBank432 A E.e2) i:=ENNReal.tsum_mul_left
      _≤_:=mul_le_mul_left' (hP2.1 i) _
  · intro j
    calc
      _≤∑'i:I×Fin 3,2*actualOldNativeColorPathMatrixPrice432 (actualNativePathEnvelopePriceBank432 A E.e2) i j:=ENNReal.tsum_le_tsum (fun i=>(h i j).2.2)
      _=2*actualOldNativeColorPathColPrice432 (actualNativePathEnvelopePriceBank432 A E.e2) j:=ENNReal.tsum_mul_left
      _≤_:=mul_le_mul_left' (hP2.2 j) _
#print axioms actualNativeCommonPathEvaluatedDerivativeBudget432
end
end Step17Source.Occupied.Marked
