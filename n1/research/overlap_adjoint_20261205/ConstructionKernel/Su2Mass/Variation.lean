import Su2Mass.Quotient

/-! Uniform variation of the original source readings on the closed mass interval, including arbitrary gauge events. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 480000
set_option maxRecDepth 4400

variable {k d n : ℕ} {r : FixedRegulator} {m t u : ℝ}

variable {P : SourcePolynomial r}

theorem normalized_difference (hm : m ∈ Set.Icc (0:ℝ) 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (U : r.gaugeConfig) (h : finiteTest r 1 P) :
    ‖testDensity r m P U / denominator (n := r.geometry.n) r.beta m -
      testDensity r t P U / denominator (n := r.geometry.n) r.beta t‖ ≤
    massWeight r 1 U / massZ r 1 * (massPrice r * |m-t| * testNorm r 1 P) := by
  rw [← massZ_cast r m,← massZ_cast r t]
  apply (ratio_difference (positive_partition r 0 le_rfl)
    (partition_increasing r le_rfl hm.1) (partition_increasing r le_rfl ht.1)
    (test_mass hm ht U h).2 (test_mass ht hm U h).1 (partition_difference r hm ht)).trans_eq
  have h₁ := positive_partition r 1 zero_le_one
  have h₀ := positive_partition r 0 le_rfl
  unfold massPrice massExpense
  field_simp
  ring

theorem variation (hm : m ∈ Set.Icc (0:ℝ) 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (S : Set r.gaugeConfig) (h : finiteTest r 1 P) :
    (∫ U in S, ‖testDensity r m P U / denominator (n := r.geometry.n) r.beta m -
      testDensity r t P U / denominator (n := r.geometry.n) r.beta t‖
      ∂linkMeasure r.geometry.n) ≤ massPrice r * |m-t| * testNorm r 1 P := by
  have hz := positive_partition r 1 zero_le_one
  let c := massPrice r * |m-t| * testNorm r 1 P
  have hi := ((mass_integrable r 1).div_const (massZ r 1)).mul_const c
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg (price_nonnegative r) (abs_nonneg _))
    (test_nonneg _ _ _)
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    hi.restrict (Eventually.of_forall fun U => normalized_difference hm ht U h)).trans ?_
  refine (setIntegral_le_integral hi (Eventually.of_forall fun U =>
    mul_nonneg (div_nonneg (nonnegative_mass_weight r 1 one_pos U) hz.le) hc)).trans_eq ?_
  rw [integral_mul_const,integral_div,← sea_integral,div_self hz.ne',one_mul]

theorem event_difference (hm : m ∈ Set.Icc (0:ℝ) 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (S : Set r.gaugeConfig) (h : finiteTest r 1 P) :
    ‖testIntegral r m P S - testIntegral r t P S‖ ≤ massPrice r * |m-t| * testNorm r 1 P := by
  rw [testIntegral,testIntegral,← MeasureTheory.integral_sub
    ((test_integrable m h).div_const _).restrict ((test_integrable t h).div_const _).restrict]
  exact (norm_integral_le_integral_norm _).trans (variation hm ht S h)

end XuGap.Su2Construction
end
