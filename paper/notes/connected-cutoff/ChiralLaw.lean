import ChiralIndex
import MinorShort
import FieldProducts
import SigmaLaw

/-! # A two-point bound using the original law and the massless denominator -/
namespace Paper.Occupied
open MeasureTheory Reflection
open scoped ComplexOrder
noncomputable section

variable {N : ℕ+} (cut : Lattice N) {μ : Measure (GaugeField (N*2))} [IsFiniteMeasure μ]
    (h : ∀ᵐ U ∂μ, Regular (fermionLinks U))
    {O B : GaugeField (N*2) → Grassmann N}

omit [IsFiniteMeasure μ] in
theorem positive_norm_moment
    (hb : ∀ᵐ U ∂μ, 0 ≤ amplitude cut (fermionLinks U) (B U)) :
    (∫ U, ‖amplitude cut (fermionLinks U) (B U)‖ ∂μ) = ‖baseMoment cut μ B‖ := by
  have e : baseMoment cut μ B = ((∫ U, ‖amplitude cut (fermionLinks U) (B U)‖ ∂μ : ℝ) : ℂ) := by
    rw [baseMoment,← integral_complex_ofReal]
    exact integral_congr_ae (hb.mono fun U hu => Complex.eq_coe_norm_of_nonneg hu)
  rw [e,Complex.norm_real,Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]

include h in
theorem chiral_moment_absolute (ho : Tame O) (ht : Tame B)
    (hb : ∀ᵐ U ∂μ, 0 ≤ amplitude cut (fermionLinks U) (B U))
    (hc : ∀ᵐ U ∂μ, 4 * ‖amplitude cut (fermionLinks U) (O U)‖^2 ≤
      ‖gluinoIntegral cut (fermionLinks U) 0 0‖ * ‖amplitude cut (fermionLinks U) (B U)‖) :
    4 * (∫ U, ‖amplitude cut (fermionLinks U) (O U)‖ ∂μ)^2 ≤
      massPartition cut μ 0 * ‖baseMoment cut μ B‖ := by
  rw [← positive_norm_moment cut hb]
  have hz := (gluino_mass_integrable cut h 0).norm
  have hf := (amplitude_integrable cut h ht).norm
  have hu := (amplitude_integrable cut h ho).norm
  have d := integral_geometric_bound (show (0:ℝ) ≤ 1/2 by norm_num) hz hf hu
    (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => norm_nonneg _)
    (ae_of_all _ fun _ => norm_nonneg _) (by
      filter_upwards [hc] with U hp
      rw [one_div,inv_mul_eq_div,le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
      apply Real.le_sqrt_of_sq_le
      nlinarith)
  unfold massPartition
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (by norm_num : (0:ℝ) < 2)] at d
  have e := Real.sq_sqrt (mul_nonneg
    (integral_nonneg (μ:=μ) (fun U => norm_nonneg (gluinoIntegral cut (fermionLinks U) 0 0)))
    (integral_nonneg (μ:=μ) (fun U => norm_nonneg (amplitude cut (fermionLinks U) (B U)))))
  rw [← e,show (4:ℝ) = 2^2 by norm_num,← mul_pow,mul_comm (2:ℝ)]
  exact pow_le_pow_left₀ (mul_nonneg (integral_nonneg fun _ => norm_nonneg _) (by norm_num)) d _

end
end Paper.Occupied
