import ActualNativeStrengthenedLeafJetBudget432
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
variable {I J K Read:Type}

/-- Exact common strengthened price for the same original product
occurrence. Sum the original lengths, retaining the Cartesian middle
path and full color matrix product. -/
theorem actualNativeStrengthenedJetMul432(A:ActualCountableColorPath I J Read)(B:ActualCountableColorPath J K Read)
    (P:ActualNativeCommonPathJetEnvelope432 A)(Q:ActualNativeCommonPathJetEnvelope432 B)
    (lA:∀i j,A.Path i j→ℝ)(lB:∀i j,B.Path i j→ℝ)(ν:ℝ)(a b:ActualNativeJetTriple432)
    (ha:ActualNativePathJetBudgetTriple432 (actualNativeStrengthenedWeight432 A lA ν)
      (actualNativeStrengthenedCommonEnvelope432 A P lA ν) a)
    (hb:ActualNativePathJetBudgetTriple432 (actualNativeStrengthenedWeight432 B lB ν)
      (actualNativeStrengthenedCommonEnvelope432 B Q lB ν) b):
    ActualNativePathJetBudgetTriple432 (actualNativeStrengthenedWeight432 (A.mul B)
      (fun i k p=>lA i p.1 p.2.1+lB p.1 k p.2.2) ν)
      (actualNativeStrengthenedCommonEnvelope432 (A.mul B) (actualNativePathCommonJetMul432 A B P Q)
        (fun i k p=>lA i p.1 p.2.1+lB p.1 k p.2.2) ν) (a.mul b):=by
  have h:=ha.mul hb
  constructor
  · convert h.value using 1
    unfold actualNativePathEnvelopePriceBank432 actualNativePathWithCoeff432 actualNativeStrengthenedWeight432 ActualCountableColorPath.mul
    congr 1
    funext i j p
    dsimp only
    rw [mul_add,Real.exp_add]
    ring
  · convert h.first using 1
    unfold actualNativePathEnvelopePriceBank432 actualNativePathWithCoeff432 actualNativeStrengthenedWeight432 ActualCountableColorPath.mul
    congr 1
    funext i j p
    dsimp only
    rw [mul_add,Real.exp_add]
    ring
  · convert h.second using 1
    unfold actualNativePathEnvelopePriceBank432 actualNativePathWithCoeff432 actualNativeStrengthenedWeight432 ActualCountableColorPath.mul
    congr 1
    funext i j p
    dsimp only
    rw [mul_add,Real.exp_add]
    ring

theorem actualNativeStrengthenedJetAdd432(A B:ActualCountableColorPath I J Read)
    (P:ActualNativeCommonPathJetEnvelope432 A)(Q:ActualNativeCommonPathJetEnvelope432 B)
    (lA:∀i j,A.Path i j→ℝ)(lB:∀i j,B.Path i j→ℝ)(ν:ℝ)(a b:ActualNativeJetTriple432)
    (ha:ActualNativePathJetBudgetTriple432 (actualNativeStrengthenedWeight432 A lA ν)
      (actualNativeStrengthenedCommonEnvelope432 A P lA ν) a)
    (hb:ActualNativePathJetBudgetTriple432 (actualNativeStrengthenedWeight432 B lB ν)
      (actualNativeStrengthenedCommonEnvelope432 B Q lB ν) b):
    ActualNativePathJetBudgetTriple432 (actualNativeStrengthenedWeight432 (A.add B)
      (fun i j p=>Sum.elim (lA i j) (lB i j) p) ν)
      (actualNativeStrengthenedCommonEnvelope432 (A.add B) (actualNativePathCommonJetAdd432 A B P Q)
        (fun i j p=>Sum.elim (lA i j) (lB i j) p) ν) (a.add b):=by
  have h:=ha.add hb
  constructor
  · convert h.value using 1
    unfold actualNativePathEnvelopePriceBank432 actualNativePathWithCoeff432 actualNativeStrengthenedWeight432 ActualCountableColorPath.add
    congr 1
    funext i j p
    cases p <;> rfl
  · convert h.first using 1
    unfold actualNativePathEnvelopePriceBank432 actualNativePathWithCoeff432 actualNativeStrengthenedWeight432 ActualCountableColorPath.add
    congr 1
    funext i j p
    cases p <;> rfl
  · convert h.second using 1
    unfold actualNativePathEnvelopePriceBank432 actualNativePathWithCoeff432 actualNativeStrengthenedWeight432 ActualCountableColorPath.add
    congr 1
    funext i j p
    cases p <;> rfl

theorem actualNativeStrengthenedJetAdj432(A:ActualCountableColorPath I J Read)
    (P:ActualNativeCommonPathJetEnvelope432 A)(lA:∀i j,A.Path i j→ℝ)(ν:ℝ)(a:ActualNativeJetTriple432)
    (ha:ActualNativePathJetBudgetTriple432 (actualNativeStrengthenedWeight432 A lA ν)
      (actualNativeStrengthenedCommonEnvelope432 A P lA ν) a):
    ActualNativePathJetBudgetTriple432 (actualNativeStrengthenedWeight432 A.adj
      (fun j i p=>lA i j p) ν)
      (actualNativeStrengthenedCommonEnvelope432 A.adj (actualNativePathCommonJetAdj432 A P)
        (fun j i p=>lA i j p) ν) a:=ha.adj

theorem actualNativeStrengthenedJetScale432(A:ActualCountableColorPath I J Read)
    (P:ActualNativeCommonPathJetEnvelope432 A)(lA:∀i j,A.Path i j→ℝ)(ν:ℝ)(a:ActualNativeJetTriple432)(z:ℂ)
    (ha:ActualNativePathJetBudgetTriple432 (actualNativeStrengthenedWeight432 A lA ν)
      (actualNativeStrengthenedCommonEnvelope432 A P lA ν) a):
    ActualNativePathJetBudgetTriple432 (actualNativeStrengthenedWeight432 (A.scale z) lA ν)
      (actualNativeStrengthenedCommonEnvelope432 (A.scale z) (actualNativePathCommonJetScale432 A P z) lA ν) (a.scale z):=ha.scale z
#print axioms actualNativeStrengthenedJetMul432
#print axioms actualNativeStrengthenedJetAdd432
#print axioms actualNativeStrengthenedJetAdj432
#print axioms actualNativeStrengthenedJetScale432
end
end Step17Source.Occupied.Marked
