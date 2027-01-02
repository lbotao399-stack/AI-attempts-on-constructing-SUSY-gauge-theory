import ActualNativeStrengthenedWeightAlgebra432
import ActualNativeJetBudgetTriple432
import ActualNativeStructuralZeroMask432
namespace Step17Source.Occupied.Marked
open scoped Matrix BigOperators ENNReal
noncomputable section
set_option quotPrecheck false
variable {I J Read:Type}
def actualNativeStrengthenedCommonEnvelope432(A:ActualCountableColorPath I J Read)
    (P:ActualNativeCommonPathJetEnvelope432 A)(ℓ:∀i j,A.Path i j→ℝ)(ν:ℝ):
    ActualNativeCommonPathJetEnvelope432 (actualNativeStrengthenedWeight432 A ℓ ν) where
  e0:=P.e0
  e1:=P.e1
  e2:=P.e2
  pos0:=P.pos0
  pos1:=P.pos1
  pos2:=P.pos2
theorem actualNativeStrengthenedLeafJetBudget432(A B:ActualCountableColorPath I J Read)
    (P:ActualNativeCommonPathJetEnvelope432 A)(Q:ActualNativeCommonPathJetEnvelope432 B)
    (ℓ:∀i j,A.Path i j→ℝ)(ν:ℝ)(hAB:actualNativeStrengthenedWeight432 A ℓ ν=B)
    (b:ActualNativeJetTriple432)(hQ:ActualNativePathJetBudgetTriple432 B Q b)
    (hMono:∀i j p c d,
      let p':B.Path i j:=cast (congrArg (fun C:ActualCountableColorPath I J Read=>C.Path i j) hAB) p
      P.e0 i j p c d≤Q.e0 i j p' c d∧
      P.e1 i j p c d≤Q.e1 i j p' c d∧P.e2 i j p c d≤Q.e2 i j p' c d):
    ActualNativePathJetBudgetTriple432 (actualNativeStrengthenedWeight432 A ℓ ν)
      (actualNativeStrengthenedCommonEnvelope432 A P ℓ ν) b:=by
  subst B
  have h0:=fun i j p c d=>(hMono i j p c d).1
  have h1:=fun i j p c d=>(hMono i j p c d).2.1
  have h2:=fun i j p c d=>(hMono i j p c d).2.2
  exact ⟨actualNativeEnvelopePriceMono432 (actualNativeStrengthenedWeight432 A ℓ ν) _ _ P.pos0 h0 _ hQ.value,
    actualNativeEnvelopePriceMono432 (actualNativeStrengthenedWeight432 A ℓ ν) _ _ P.pos1 h1 _ hQ.first,
    actualNativeEnvelopePriceMono432 (actualNativeStrengthenedWeight432 A ℓ ν) _ _ P.pos2 h2 _ hQ.second⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativeStrengthenedLeafJetBudget432
