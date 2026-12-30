import Mathlib

/-! The bra, kinetic reference and the integration can
depend on the assignment of the whole ordered string. A forbidden
assignment has zero functional. No factors are commuted. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A]
    {n k : ℕ} {M B R : ℝ}

def orderedFactors (l : A →L[ℂ] ℂ) (x : Fin n → E →L[ℂ] A) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => E) ℂ :=
  l.compContinuousMultilinearMap
    ((ContinuousMultilinearMap.mkPiAlgebraFin ℂ n A).compContinuousLinearMap x)

omit [NormOneClass A] in
theorem ordered_factors_apply (l : A →L[ℂ] ℂ) (x : Fin n → E →L[ℂ] A) (v : Fin n → E) :
    orderedFactors l x v = l (List.ofFn fun i => x i (v i)).prod := by
  simp [orderedFactors,ContinuousMultilinearMap.mkPiAlgebraFin_apply]

theorem ordered_factors_bound (l : A →L[ℂ] ℂ) (x : Fin n → E →L[ℂ] A)
    (hl : ‖l‖ ≤ M) {w : Fin n → ℝ} (hx : ∀ i, ‖x i‖ ≤ w i) :
    ‖orderedFactors l x‖ ≤ M * ∏ i, w i := by
  have he := (ContinuousMultilinearMap.mkPiAlgebraFin ℂ n A).norm_compContinuousLinearMap_le x
  rw [ContinuousMultilinearMap.norm_mkPiAlgebraFin,one_mul] at he
  exact (l.norm_compContinuousMultilinearMap_le _).trans
    (mul_le_mul hl (he.trans (Finset.prod_le_prod (fun i _ => norm_nonneg _)
      (fun i _ => hx i))) (norm_nonneg _) ((norm_nonneg _).trans hl))

theorem label_price (w : Fin k → ℝ) (n : ℕ) :
    (∑ f : Fin n → Fin k, ∏ i, w (f i)) = (∑ j, w j)^n := by
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    (Fintype.prod_sum (fun (_ : Fin n) (j : Fin k) => w j)).symm

#print axioms XuGap.SelectedSector.orderedFactors
#print axioms XuGap.SelectedSector.ordered_factors_apply
#print axioms XuGap.SelectedSector.ordered_factors_bound
#print axioms XuGap.SelectedSector.label_price
end XuGap.SelectedSector
