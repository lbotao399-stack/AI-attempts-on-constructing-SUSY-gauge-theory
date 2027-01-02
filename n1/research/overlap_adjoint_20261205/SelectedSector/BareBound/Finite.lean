import BareBound.Dominated

/-! Bounded measurable rows are sufficient. There is no hypothesis of nonzero fermion determinant for the individual configurations. -/
namespace XuGap.BareBound
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator
variable {n k : ℕ} [NeZero n] (β m : ℝ) (F : Config n → Fin k → Slot n → ℂ)

theorem gauge_integrable :
    Integrable (fun A => ‖gaugeDensity β A‖) (linkMeasure n) := by
  letI : IsFiniteMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  exact ((ActualU1GaugeContinuityU01.gaugeDensity_continuous β).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).norm

theorem bounded {B : Fin k → ℝ}
    (hF : ∀ i j, Measurable (fun A => F A i j)) (b : ∀ A i j, ‖F A i j‖ ≤ B i)
    (d : ∀ A : Config n, ‖majoranaMatrix A m‖ ≤ max 1 |m|) :
    Integrable (fun A => (gaugeDensity β A : ℂ) * fieldWord A m k (F A)) (linkMeasure n) :=
  (controlled β m F (B:=fun _ => B) hF b d ((gauge_integrable β).mul_const _)).1

theorem bounded_price {B : Fin k → ℝ}
    (hF : ∀ i j, Measurable (fun A => F A i j)) (b : ∀ A i j, ‖F A i j‖ ≤ B i)
    (d : ∀ A : Config n, ‖majoranaMatrix A m‖ ≤ max 1 |m|) :
    ‖numerator β m k F‖ ≤
      ((slotCount n).factorial * (max 1 |m|)^((slotCount n-k)/2) /
        (2^((slotCount n-k)/2) * ((slotCount n-k)/2).factorial)) *
      ((∫ A, ‖gaugeDensity β A‖ ∂linkMeasure n) * ∏ i, B i) := by
  rw [← integral_mul_const]
  exact (controlled β m F (B:=fun _ => B) hF b d ((gauge_integrable β).mul_const _)).2

end
end XuGap.BareBound
#print axioms XuGap.BareBound.gauge_integrable
#print axioms XuGap.BareBound.bounded
#print axioms XuGap.BareBound.bounded_price
