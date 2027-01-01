import BareBound.Affine

/-! The original bare integral accepts Borel sources controlled by a single integrable product under the original gauge weight. This form permits correlated and field-dependent row costs. -/
namespace XuGap.BareBound
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator
variable {n k : ℕ} [NeZero n] (β m : ℝ) (F : Config n → Fin k → Slot n → ℂ)

variable {B : Config n → Fin k → ℝ}
    (hF : ∀ i j, Measurable (fun A => F A i j))
    (b : ∀ A i j, ‖F A i j‖ ≤ B A i)
    (d : ∀ A : Config n, ‖majoranaMatrix A m‖ ≤ max 1 |m|)

include b d in
theorem envelope (A : Config n) :
    ‖(gaugeDensity β A : ℂ) * fieldWord A m k (F A)‖ ≤
      ((slotCount n).factorial * (max 1 |m|)^((slotCount n-k)/2) /
        (2^((slotCount n-k)/2) * ((slotCount n-k)/2).factorial)) *
      (‖gaugeDensity β A‖ * ∏ i, B A i) := by
  have h : ∀ i, 0 ≤ B A i := fun i => (norm_nonneg _).trans (b A i (Classical.arbitrary _))
  have e := ordered (A:=orderedMatrix (majoranaMatrix A m))
    (F:=fun i j => F A i ((slotOrder n).symm j)) (le_trans zero_le_one (le_max_left 1 |m|))
    h (fun _ _ => (coordinate (majoranaMatrix A m) _ _).trans (d A)) (fun i _ => b A i _)
  rw [norm_mul,Complex.norm_real]
  refine (mul_le_mul_of_nonneg_left e (norm_nonneg (gaugeDensity β A))).trans_eq ?_
  ring

include hF b d in
theorem controlled (a : Integrable (fun A => ‖gaugeDensity β A‖ * ∏ i, B A i) (linkMeasure n)) :
    Integrable (fun A => (gaugeDensity β A : ℂ) * fieldWord A m k (F A)) (linkMeasure n) ∧
    ‖numerator β m k F‖ ≤
      ((slotCount n).factorial * (max 1 |m|)^((slotCount n-k)/2) /
        (2^((slotCount n-k)/2) * ((slotCount n-k)/2).factorial)) *
      (∫ A, ‖gaugeDensity β A‖ * (∏ i, B A i) ∂linkMeasure n) := by
  have h := (Complex.measurable_ofReal.comp
    (ActualU1GaugeContinuityU01.gaugeDensity_continuous (n:=n) β).measurable).mul
      (WeightedTree.word_measurable m hF)
  have e := Filter.Eventually.of_forall (f:=ae (linkMeasure n)) (envelope β m F b d)
  refine ⟨(a.const_mul _).mono' h.aestronglyMeasurable e,?_⟩
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le (a.const_mul _) e

end
end XuGap.BareBound
#print axioms XuGap.BareBound.envelope
#print axioms XuGap.BareBound.controlled
