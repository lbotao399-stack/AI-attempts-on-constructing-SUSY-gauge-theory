import TargetReconstruction.Twisted.Nonneg

/-! A bounded real statistic, tilted by a complex coupling. -/

namespace TargetVacuumContinuation
open MeasureTheory Filter Paper TargetReconstruction
open scoped Topology
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {S w : Ω → ℝ} {C : ℝ}

/-- Only the parameter of the exponential varies. -/
def tilt (μ : Measure Ω) (S w : Ω → ℝ) (z : ℂ) : ℂ :=
  ∫ U, Complex.exp (z * S U) * w U ∂μ

omit [MeasurableSpace Ω] in
theorem exp_le (hc : ∀ U, |S U| ≤ C) (U : Ω) {z : ℂ} {b : ℝ} (h : |z.re| ≤ b) :
    ‖Complex.exp (z * S U)‖ ≤ Real.exp (b * C) := by
  rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Real.exp_le_exp]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul h (hc U) (abs_nonneg _) ((abs_nonneg _).trans h)

theorem density (hs : Measurable S) (hc : ∀ U, |S U| ≤ C) (hw : Integrable w μ) (z : ℂ) :
    Integrable (fun U => Complex.exp (z * S U) * w U) μ := by
  have h : Measurable (fun U => Complex.exp (z * S U)) :=
    (Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp hs).const_mul z))
  exact hw.ofReal.bdd_mul (c := Real.exp (|z.re| * C)) h.aestronglyMeasurable
    (Eventually.of_forall fun U => exp_le hc U le_rfl)

theorem marked (hs : Measurable S) (hc : ∀ U, |S U| ≤ C) (hw : Integrable w μ) :
    Integrable (fun U => S U * w U) μ :=
  hw.bdd_mul (c := C) hs.aestronglyMeasurable (Eventually.of_forall fun U => by
    rw [Real.norm_eq_abs]
    exact hc U)

end
end TargetVacuumContinuation

#print axioms TargetVacuumContinuation.tilt
#print axioms TargetVacuumContinuation.exp_le
#print axioms TargetVacuumContinuation.density
#print axioms TargetVacuumContinuation.marked
