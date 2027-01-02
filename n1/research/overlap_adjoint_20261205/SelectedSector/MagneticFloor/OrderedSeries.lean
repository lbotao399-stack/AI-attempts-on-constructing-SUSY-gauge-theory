import SelectedSector.OrderedFactors

/-! Use one label per occurrence, with the position in the
operator product fixed before taking the norm. The factorial is
part of the ordered expansion. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A]
    {n k : ℕ} {M B R : ℝ}

variable (w : Fin k → ℝ) (l : ∀ n, (Fin n → Fin k) → A →L[ℂ] ℂ)
    (x : ∀ n, (Fin n → Fin k) → Fin n → E →L[ℂ] A)

def orderedSeries : FormalMultilinearSeries ℂ E ℂ := fun n =>
  ((n.factorial : ℂ)⁻¹) • ∑ j : Fin n → Fin k, orderedFactors (l n j) (x n j)

omit [NormOneClass A] in
theorem ordered_series_apply (v : E) (n : ℕ) :
    orderedSeries l x n (fun _ => v) =
      (n.factorial:ℂ)⁻¹ * ∑ j : Fin n → Fin k,
        l n j (List.ofFn fun i => x n j i v).prod := by
  simp [orderedSeries,ContinuousMultilinearMap.sum_apply,ordered_factors_apply]

theorem ordered_series_price (hw : ∀ i, 0 ≤ w i) (hb : ∑ i, w i ≤ B) (hm : 0 ≤ M)
    (hl : ∀ n j, ‖l n j‖ ≤ M) (hx : ∀ n j i, ‖x n j i‖ ≤ w (j i)) (n : ℕ) :
    ‖orderedSeries l x n‖ ≤ M * (B^n/(n.factorial:ℝ)) := by
  refine (norm_smul ((n.factorial:ℂ)⁻¹) (∑ j : Fin n → Fin k,
    orderedFactors (l n j) (x n j))).le.trans ?_
  rw [norm_inv,Complex.norm_natCast]
  have h : ‖∑ j : Fin n → Fin k, orderedFactors (l n j) (x n j)‖ ≤ M*B^n := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ =>
      ordered_factors_bound (l n j) (x n j) (hl n j) (w:=fun i => w (j i)) (hx n j)).trans ?_
    rw [←Finset.mul_sum,label_price]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg (fun i _ => hw i)) hb n) hm
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)

#print axioms XuGap.SelectedSector.orderedSeries
#print axioms XuGap.SelectedSector.ordered_series_apply
#print axioms XuGap.SelectedSector.ordered_series_price
end XuGap.SelectedSector
