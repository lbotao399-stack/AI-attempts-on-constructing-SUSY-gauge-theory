import TargetVacuumContinuation.Majorant

/-! Loss along the imaginary direction is controlled by the width of the support. -/

namespace TargetVacuumContinuation
open MeasureTheory Filter Paper TargetReconstruction
open scoped Topology
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {S w : Ω → ℝ} {C : ℝ}

theorem cosine (hs : Measurable S) (hc : ∀ U, |S U| ≤ C) (hi : Integrable w μ)
    (hw : ∀ U, 0 ≤ w U) (z : ℂ) (h : |z.im| * C ≤ Real.pi) :
    Real.cos (|z.im| * C) * (tilt μ S w z.re).re ≤ (tilt μ S w z).re := by
  have ir : Integrable (fun U => Real.exp (z.re * S U) * w U) μ := by
    simpa only [real_norm S hw z] using (density hs hc hi z).norm
  rw [tilt_real, Complex.ofReal_re, ← integral_const_mul, tilt]
  refine LE.le.trans_eq ?_ (integral_re (density hs hc hi z))
  refine integral_mono (ir.const_mul _) (density hs hc hi z).re fun U => ?_
  have e : |z.im * S U| ≤ |z.im| * C := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hc U) (abs_nonneg _)
  have t := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) h e
  rw [Real.cos_abs] at t
  change Real.cos (|z.im| * C) * _ ≤ (Complex.exp (z * S U) * w U).re
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.exp_re, Complex.mul_im, zero_add]
  rw [mul_assoc, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right t (hw U)) (Real.exp_pos _).le

theorem positive (hs : Measurable S) (hc : ∀ U, |S U| ≤ C) (hi : Integrable w μ)
    (hw : ∀ U, 0 ≤ w U) (cp : 0 ≤ C) (z : ℂ)
    (h : |z.im| * C < Real.pi / 2) (r : 0 < (tilt μ S w z.re).re) :
    0 < (tilt μ S w z).re := by
  have p := Real.pi_pos
  have t : 0 ≤ |z.im| * C := mul_nonneg (abs_nonneg _) cp
  exact (mul_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith,h⟩) r).trans_le
    (cosine hs hc hi hw z (by linarith))

end
end TargetVacuumContinuation

#print axioms TargetVacuumContinuation.cosine
#print axioms TargetVacuumContinuation.positive
