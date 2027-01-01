import Su2Construction.WickSymmetry

/-! Transport the product and norm of the actual Euclidean algebra.
All identities are equality of source polynomials, before integration. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000

open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied

variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}

open Torus
variable {n k : ℕ} [NeZero n]

variable (r : FixedRegulator) (P Q R : SourcePolynomial r)

theorem chart_cancel (z : ℂ) : chart r (-z) (chart r z P) = P :=
  funext fun _ => wick_cancel z _

theorem chart_insert : chart r 1 (chart r (-1) P) = P := by
  simpa only [neg_neg] using chart_cancel r P (-1)

theorem chart_injective (z : ℂ) : Function.Injective (chart r z) :=
  (show Function.LeftInverse (chart r (-z)) (chart r z) from fun _ => chart_cancel _ _ _).injective

theorem product_read : chart r 1 (composeChart r P Q) = chart r 1 P * chart r 1 Q :=
  chart_insert _ _

theorem product_insert : composeChart r (chart r (-1) P) (chart r (-1) Q) =
    chart r (-1) (P*Q) := by
  rw [composeChart,chart_insert,chart_insert]

theorem product_associative :
    composeChart r (composeChart r P Q) R = composeChart r P (composeChart r Q R) := by
  apply chart_injective r 1
  simp only [product_read,mul_assoc]

theorem product_pair (u v : SourceRow r) (U : r.gaugeConfig) :
    composeChart r (fun V => gen (u V)) (fun V => gen (v V)) U =
      gen (u U) * gen (v U) + contactForm r.geometry.n (u U) (v U) • (1 : Bra r.slots) := by
  simp only [composeChart,chart,Pi.mul_apply,wick_letter,wick_pair,neg_one_mul,neg_smul,
    sub_neg_eq_add]

theorem product_move (τ : Move r.geometry.n) :
    moveSource r τ (composeChart r P Q) = composeChart r (moveSource r τ P) (moveSource r τ Q) := by
  unfold composeChart
  rw [chart_move]
  have h : moveSource r τ (chart r 1 P * chart r 1 Q) =
      moveSource r τ (chart r 1 P) * moveSource r τ (chart r 1 Q) :=
    funext fun _ => map_mul _ _ _
  rw [h,chart_move,chart_move]

theorem product_reflected :
    reflected r (composeChart r P Q) = composeChart r (reflected r Q) (reflected r P) := by
  simp only [composeChart,chart_reflected,star_neg,star_one,reflected_mul]

theorem product_evaluation (m : ℝ) (S : Set r.gaugeConfig) :
    testIntegral r m (chart r 1 (composeChart r (chart r (-1) P) (chart r (-1) Q))) S =
      testIntegral r m (P * Q) S := by rw [product_read,chart_insert,chart_insert]

theorem pairing_evaluation (m : ℝ) :
    testIntegral r m (chart r 1 (composeChart r (reflected r (chart r (-1) P))
      (chart r (-1) Q))) Set.univ = timePair r m P Q := by
  rw [product_read,chart_reflected,star_neg,star_one,chart_insert,chart_insert]
  rfl

variable {r P Q}

theorem product_bound {m : ℝ} (hp : 0 < μ) (ht : μ ≤ 1) (hm : μ ≤ m)
    (h : finiteTest r μ (chart r 1 P)) (g : finiteTest r μ (chart r 1 Q)) :
    chartNorm r μ (composeChart r P Q) ≤ chartNorm r μ P * chartNorm r μ Q ∧
    ‖testIntegral r m (chart r 1 (composeChart r (reflected r P) Q)) Set.univ‖ ≤
      chartNorm r μ P * chartNorm r μ Q := by
  simp only [chartNorm,product_read,show chart r 1 (reflected r P) =
    reflected r (chart r 1 P) by rw [chart_reflected,star_one]]
  exact ⟨test_mul h g,pairing_bound hp ht hm h g⟩

theorem chart_isometry (s : ℤ) :
    chartNorm r μ (timeShift r s P) = chartNorm r μ P ∧
    chartNorm r μ (reflected r P) = chartNorm r μ P := by
  unfold chartNorm
  constructor
  · rw [timeShift,← chart_move]
    exact time_isometry _ _ _
  · have h := reflected_isometry (chart r 1 P) μ
    rwa [chart_reflected,star_one] at h

end XuGap.Su2Construction
end
