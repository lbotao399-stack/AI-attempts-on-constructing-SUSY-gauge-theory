import TargetVacuumContinuation.Moments

/-! Domination on vertical lines by the same real integral, including the fully marked coefficients. -/

namespace TargetVacuumContinuation
open MeasureTheory Filter Paper TargetReconstruction
open scoped Topology
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {S w : Ω → ℝ} {C : ℝ}

theorem vertical (μ : Measure Ω) (S : Ω → ℝ) (hw : ∀ U, 0 ≤ w U) (z : ℂ) :
    ‖tilt μ S w z‖ ≤ (tilt μ S w z.re).re := by
  rw [tilt_real, Complex.ofReal_re]
  apply (norm_integral_le_integral_norm _).trans
  simp only [real_norm S hw z, le_refl]

theorem jet_le (hs : Measurable S) (hc : ∀ U, |S U| ≤ C) (hi : Integrable w μ)
    (hw : ∀ U, 0 ≤ w U) (k : ℕ) (z : ℂ) :
    ‖iteratedDeriv k (tilt μ S w) z‖ ≤ C ^ k * (tilt μ S w z.re).re := by
  rw [moments hs hc hi, tilt_real, Complex.ofReal_re, ← integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  have ir : Integrable (fun U => Real.exp (z.re * S U) * w U) μ := by
    simpa only [real_norm S hw z] using (density hs hc hi z).norm
  refine integral_mono (density hs hc (powers hs hc hi k) z).norm (ir.const_mul _)
    fun U => ?_
  dsimp only
  rw [Complex.ofReal_mul, mul_left_comm, norm_mul, real_norm S hw z,
    Complex.norm_real, Real.norm_eq_abs, abs_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hc U) _)
    (mul_nonneg (Real.exp_pos _).le (hw U))

theorem vanish (hs : Measurable S) (hc : ∀ U, |S U| ≤ C) (hi : Integrable w μ)
    (hw : ∀ U, 0 ≤ w U) (b : ℝ) :
    tilt μ S w b = 0 ↔ w =ᵐ[μ] 0 := by
  constructor
  · intro hb
    have i := density hs hc hi (b : ℂ)
    have h := congrArg Complex.re hb
    rw [tilt_real, Complex.ofReal_re, Complex.zero_re] at h
    have n : (∫ U, ‖Complex.exp ((b : ℂ) * S U) * w U‖ ∂μ) = 0 := by
      simpa only [real_norm S hw, Complex.ofReal_re] using h
    have hz := (integral_eq_zero_iff_of_nonneg (fun U => norm_nonneg _) i.norm).mp n
    filter_upwards [hz] with U hu
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp (norm_eq_zero.mp hu)).resolve_left
      (Complex.exp_ne_zero _))
  · intro h
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h] with U hu
    simp [hu]

end
end TargetVacuumContinuation

#print axioms TargetVacuumContinuation.vertical
#print axioms TargetVacuumContinuation.jet_le
#print axioms TargetVacuumContinuation.vanish
