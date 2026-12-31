import OriginalActualWickGeneratedBase851

/-! The existing original actual generated source is stated at one
exterior output coefficient. Recover its COMPLETE finite output vector
from the same actual Wick record and path assignment roster before
choosing any output coefficient. No new source coefficients or supports. -/
noncomputable section
namespace XuGap.ActualWickGeneratedBase851
open scoped BigOperators
open ActualWickOrderedRecords851 ActualWickRecordCoverage851 ActualWickRecordDecoration851
  ActualRecordPathAssignments851 ActualSignedWickAssignmentRead851
  ActualOrderedPathProduct851 ActualExteriorCoefficientRead851 ActualGeneratedPathRow851
variable {n : ℕ} {Out : Type} [LinearOrder Out]
variable {O : Fin n → Type} [∀ i,Fintype (O i)]
variable {P : (i : Fin n) → Fin n → Type} [∀ i j,Fintype (P i j)]

/-- Full ordered native Wick/open transfer: same literal vector underneath
originalActualBaseRead, prior to choosing output slot set. -/
def originalActualBaseVector (a : ∀ i,O i → ℂ) (c : ∀ i j,P i j → ℂ)
    (target : ∀ i,O i → Out) (h : ℝ) :
    ExteriorAlgebra ℂ (Out →₀ ℂ) :=
  actualOpenTransfer (trueOpenKernel a target)
    (actualWickState (signedBasis (Fin n))
      (signedContraction (Fin n) (truePairKernel c h)) (List.finRange n))

/-- Keep every actual generated Wick record and every actual valid path
assignment before applying a coordinate read. Invalid assignments carry
the existing exact masked zero. -/
def generatedActualVector (a : ∀ i,O i → ℂ) (c : ∀ i j,P i j → ℂ)
    (target : ∀ i,O i → Out) (h : ℝ) :
    ExteriorAlgebra ℂ (Out →₀ ℂ) := by
  classical
  exact ∑ d : (∀ i,SlotChoice (O:=O) (P:=P) i),
    ∑ t ∈ actualOrderedRecordRoster n,
      t.sign • actualOrderedProduct n (fun i => markedSlotValue
        (actualRecordDecoration (Function.Embedding.refl _) t.pairs) a c target h i (d i))

theorem generatedActualVector_coeff (a : ∀ i,O i → ℂ) (c : ∀ i j,P i j → ℂ)
    (target : ∀ i,O i → Out) (h : ℝ) (out : Finset Out) :
    actualOutputCoefficient out (generatedActualVector a c target h) =
      ∑ d : (∀ i,SlotChoice (O:=O) (P:=P) i), generatedActualPayload a c target h out d := by
  classical
  simp only [generatedActualVector,generatedActualPayload,map_sum,actualRecordPathRead]

theorem originalActualBaseVector_coeff (a : ∀ i,O i → ℂ) (c : ∀ i j,P i j → ℂ)
    (target : ∀ i,O i → Out) (h : ℝ) (out : Finset Out) :
    actualOutputCoefficient out (originalActualBaseVector a c target h) =
      originalActualBaseRead a c target h out := rfl

/-- Exact complete vector source, not only one selected coefficient.
All output ranks, including empty and singular/zero components, are
retained. The proof is the existing generated-base identity at every
true exterior basis coordinate. -/
theorem actualGeneratedFullVectorExact (a : ∀ i,O i → ℂ)
    (c : ∀ i j,P i j → ℂ) (target : ∀ i,O i → Out) (h : ℝ) :
    generatedActualVector a c target h = originalActualBaseVector a c target h := by
  apply (actualOutputBasis (O:=Out)).repr.injective
  ext out
  change actualOutputCoefficient out (generatedActualVector a c target h) =
    actualOutputCoefficient out (originalActualBaseVector a c target h)
  rw [generatedActualVector_coeff,originalActualBaseVector_coeff]
  exact (actualGeneratedBaseExact a c target h out).symm

#print axioms generatedActualVector_coeff
#print axioms actualGeneratedFullVectorExact
end XuGap.ActualWickGeneratedBase851
