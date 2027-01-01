import TargetVacuumContinuation.Differentiate

/-! Exact raw plaquette moments of all orders. -/

namespace TargetVacuumContinuation
open MeasureTheory Filter Paper TargetReconstruction
open scoped Topology
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {S w : Ω → ℝ} {C : ℝ}

theorem powers (hs : Measurable S) (hc : ∀ U, |S U| ≤ C) (hw : Integrable w μ) (k : ℕ) :
    Integrable (fun U => S U ^ k * w U) μ := by
  induction k with
  | zero => simpa only [pow_zero, one_mul] using hw
  | succ k ih => simpa only [pow_succ', mul_assoc] using marked hs hc ih

theorem moments (hs : Measurable S) (hc : ∀ U, |S U| ≤ C) (hw : Integrable w μ) (k : ℕ) :
    iteratedDeriv k (tilt μ S w) = tilt μ S (fun U => S U ^ k * w U) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext z
    simpa only [pow_succ', mul_assoc] using
      (coupled hs hc (powers hs hc hw k) z).deriv

theorem tilt_real (μ : Measure Ω) (S w : Ω → ℝ) (b : ℝ) :
    tilt μ S w b = ((∫ U, Real.exp (b * S U) * w U ∂μ : ℝ) : ℂ) := by
  rw [tilt, ← integral_complex_ofReal]
  simp only [Complex.ofReal_mul, Complex.ofReal_exp]

omit [MeasurableSpace Ω] in
theorem real_norm (S : Ω → ℝ) (hw : ∀ U, 0 ≤ w U) (z : ℂ) (U : Ω) :
    ‖Complex.exp (z * S U) * w U‖ = Real.exp (z.re * S U) * w U := by
  rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw U)]

end
end TargetVacuumContinuation

#print axioms TargetVacuumContinuation.powers
#print axioms TargetVacuumContinuation.moments
#print axioms TargetVacuumContinuation.tilt_real
#print axioms TargetVacuumContinuation.real_norm
