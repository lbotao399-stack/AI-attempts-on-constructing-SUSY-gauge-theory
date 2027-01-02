import MinorField

/-! # Integrate the minor bound without taking any pointwise vacuum quotient -/
namespace Paper.Occupied
open MeasureTheory ConnectedCutoff
open scoped ComplexOrder
noncomputable section
variable {N : ℕ+} {m : ℝ} {k : ℕ}

/-- This also applies to a law containing a retained local trace factor.
The right-hand integral uses the very same gauge density. -/
theorem mass_integral_bound (cut : Lattice N) (hm : 0 < m) (hm1 : m ≤ 1)
    {μ : Measure (GaugeField (N*2))} {w : GaugeField (N*2) → ℝ}
    (hr : ∀ᵐ U ∂μ, w U ≠ 0 → Regular (fermionLinks U))
    (x : Fin k → Lattice N) (l : Fin k → Field) (Z : Matrix Field Field ℂ)
    (hi : Integrable (fun U => (w U : ℂ) * amplitude cut (fermionLinks U) (column x l Z U)) μ)
    (hv : Integrable (fun U => (w U : ℂ) * gluinoIntegral cut (fermionLinks U) m 0) μ) :
    (∫ U, ‖(w U : ℂ) * amplitude cut (fermionLinks U) (column x l Z U)‖ ∂μ) ≤
      (∏ i, ∑ a, ‖Z (l i) a‖ * minorFieldFactor (Real.sqrt m)⁻¹ a) *
        (∫ U, ‖(w U : ℂ) * gluinoIntegral cut (fermionLinks U) m 0‖ ∂μ) := by
  rw [← integral_const_mul]
  apply integral_mono_ae hi.norm (hv.norm.const_mul _)
  filter_upwards [hr] with U h
  by_cases hu : w U = 0
  · simp [hu]
  rw [norm_mul,norm_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mass_column cut U (h hu) hm hm1 x l Z) (norm_nonneg _)

theorem massive_functional_norm (w : Weight N) (cut : Lattice N)
    (hm : 0 < m) (hm1 : m ≤ 1) :
    (∫ U, ‖(w.density U : ℂ) * gluinoIntegral cut (fermionLinks U) m 0‖ ∂gaugeMeasure (N*2)) =
      ‖functional w cut m 0 (fun _ => 1)‖ := by
  let f := fun U => (w.density U : ℂ) * gluinoIntegral cut (fermionLinks U) m 0
  have h : functional w cut m 0 (fun _ => 1) =
      ((∫ U, ‖f U‖ ∂gaugeMeasure (N*2) : ℝ) : ℂ) := by
    rw [functional,← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun U => ?_)
    simp only [mul_one]
    apply Complex.eq_coe_norm_of_nonneg
    by_cases hu : w.density U = 0
    · simp [hu]
    exact mul_nonneg (show (0:ℂ) ≤ (w.density U:ℂ) from Complex.le_def.mpr ⟨w.nonneg U,rfl⟩)
      (gluino_pos cut _ (w.regular U hu) hm hm1).le
  rw [h,Complex.norm_real,Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]

variable (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c) (hm : 0 < m) (hm1 : m ≤ 1)
include hm hm1

theorem mass_reading_bound (x : Fin k → Lattice N) (l : Fin k → Field) (Z : Matrix Field Field ℂ) :
    (∫ U, ‖ConnectedCutoff.reading β c (column x l Z) U‖ ∂gaugeMeasure (N*2)) ≤
      (∏ i, ∑ a, ‖Z (l i) a‖ * minorFieldFactor (Real.sqrt m)⁻¹ a) *
        ‖functional (wilsonFamily N β hc) (opposite N) m 0 (fun _ => 1)‖ := by
  let w := wilsonFamily N β hc
  have hi := ConnectedCutoff.finite (β:=β) hc (column_tame x l Z)
  have hv := functional_integrable w (opposite N) m 0 (fun _ => 1) continuous_const
  simp only [mul_one] at hv
  rw [← massive_functional_norm _ _ hm hm1,← integral_const_mul]
  refine integral_mono hi.norm (hv.norm.const_mul _) fun U => ?_
  change ‖(w.density U:ℂ) * berezin (gaussian _ * _)‖ ≤
    _ * ‖(w.density U:ℂ) * gluinoIntegral (opposite N) (fermionLinks U) m 0‖
  by_cases hu : w.density U = 0
  · simp [hu]
  rw [norm_mul,norm_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (mass_berezin (opposite N) U (w.regular U hu) hm hm1 x l Z) (norm_nonneg _)

theorem mass_expectation_bound (x : Fin k → Lattice N) (l : Fin k → Field)
    (Z : Matrix Field Field ℂ) :
    ‖expectation β c (column x l Z)‖ ≤
      (∏ i, ∑ a, ‖Z (l i) a‖ * minorFieldFactor (Real.sqrt m)⁻¹ a) *
        (‖functional (wilsonFamily N β hc) (opposite N) m 0 (fun _ => 1)‖ /
         ‖functional (wilsonFamily N β hc) (opposite N) 0 0 (fun _ => 1)‖) := by
  rw [expectation,partition_function β hc,norm_div,norm_mul,mass_integral_norm,
    mul_one,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  exact (norm_integral_le_integral_norm _).trans (mass_reading_bound β hc hm hm1 x l Z)

theorem mass_correlation_bound (s : ℝ) (l : Fin k → Field) (Z : Matrix Field Field ℂ)
    (f : (Fin k → Space) → ℂ) :
    ‖latticeCorrelation (N:=N) s β c Z l f‖ ≤
      (∑ x : Fin k → Lattice N, |s|^(4*k) * ‖f (fun i => position s (x i))‖) *
        ((∏ i, ∑ a, ‖Z (l i) a‖ * minorFieldFactor (Real.sqrt m)⁻¹ a) *
          (‖functional (wilsonFamily N β hc) (opposite N) m 0 (fun _ => 1)‖ /
           ‖functional (wilsonFamily N β hc) (opposite N) 0 0 (fun _ => 1)‖)) := by
  rw [latticeCorrelation,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (mass_expectation_bound β hc hm hm1 x l Z) (by positivity)

end
end Paper.Occupied
