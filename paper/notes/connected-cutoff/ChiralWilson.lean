import ChiralLaw

/-! # Exact Wilson normalization for a positive chiral majorant -/
namespace Paper.Reflection
open MeasureTheory Occupied
open scoped ComplexOrder
noncomputable section
variable {N : ℕ+} (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w)
    {O B : GaugeField (N*2) → Grassmann N}

private theorem chiral_normalize {x y z : ℝ} (hz : 0 < z)
    (h : 4*x^2 ≤ z*y) :
    4*(x/z)^2 ≤ y/z := by
  rw [div_pow,← mul_div_assoc,div_le_div_iff₀ (sq_pos_of_pos hz) hz]
  exact (mul_le_mul_of_nonneg_right h hz.le).trans_eq (by ring)

theorem chiral_wilson_bound (ho : Tame O) (ht : Tame B)
    (hb : ∀ᵐ U ∂weightLaw (wilsonFamily N β hw),
      0 ≤ amplitude (opposite N) (fermionLinks U) (B U))
    (hc : ∀ᵐ U ∂weightLaw (wilsonFamily N β hw),
      4 * ‖amplitude (opposite N) (fermionLinks U) (O U)‖^2 ≤
      ‖gluinoIntegral (opposite N) (fermionLinks U) 0 0‖ *
        ‖amplitude (opposite N) (fermionLinks U) (B U)‖) :
    4 * ‖expectation β w O‖^2 ≤ ‖expectation β w B‖ := by
  let μ := weightLaw (wilsonFamily N β hw)
  let cut := opposite N
  have h := weightLaw_regular (wilsonFamily N β hw)
  have hZ := weightLaw_vacuum (wilsonFamily N β hw) cut
  have he := chiral_moment_absolute cut h ho ht hb hc
  have hm : ‖baseMoment cut μ O‖ ≤ ∫ U, ‖amplitude cut (fermionLinks U) (O U)‖ ∂μ :=
    norm_integral_le_integral_norm _
  rw [weightLaw_expectation β hw,weightLaw_expectation β hw,norm_div,norm_div,
    Complex.norm_real,Real.norm_of_nonneg hZ.le]
  exact chiral_normalize hZ
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hm 2) (by norm_num)).trans he)

end
end Paper.Reflection
