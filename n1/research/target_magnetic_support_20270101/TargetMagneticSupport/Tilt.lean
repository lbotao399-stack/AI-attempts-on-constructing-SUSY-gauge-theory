import TargetMagneticSupport.Strict

/-! Logarithmic comparison on any two real slices of a bounded positive Laplace integral. -/

namespace TargetMagneticSupport
open MeasureTheory Filter Paper TargetReconstruction
open scoped Topology
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
open TargetVacuumContinuation
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S w : Ω → ℝ} {C : ℝ}

theorem integrable (hs : Measurable S) (hc : ∀ U, |S U| ≤ C)
    (hi : Integrable w μ) (hw : ∀ U, 0 ≤ w U) (x : ℝ) :
    Integrable (fun U => Real.exp (x * S U) * w U) μ := by
  simpa only [real_norm S hw,Complex.ofReal_re] using (density hs hc hi x).norm

theorem compare (hs : Measurable S) (hc : ∀ U, |S U| ≤ C) (hi : Integrable w μ)
    (hw : ∀ U, 0 ≤ w U) (x y : ℝ) :
    (tilt μ S w x).re ≤ Real.exp (|x-y| * C) * (tilt μ S w y).re := by
  rw [tilt_real,tilt_real,Complex.ofReal_re,Complex.ofReal_re,← integral_const_mul]
  refine integral_mono (integrable hs hc hi hw x) ((integrable hs hc hi hw y).const_mul _)
    (fun U => ?_)
  rw [← mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (hw U)
  rw [Real.exp_le_exp,← sub_le_iff_le_add,← sub_mul]
  exact (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hc U) (abs_nonneg _))

theorem log_compare (hs : Measurable S) (hc : ∀ U, |S U| ≤ C) (hi : Integrable w μ)
    (hw : ∀ U, 0 ≤ w U) (x y : ℝ) (hx : 0 < (tilt μ S w x).re)
    (hy : 0 < (tilt μ S w y).re) :
    Real.log (tilt μ S w x).re - Real.log (tilt μ S w y).re ≤ |x-y| * C := by
  have e := Real.log_le_log hx (compare hs hc hi hw x y)
  rwa [Real.log_mul (Real.exp_pos _).ne' hy.ne', Real.log_exp,← sub_le_iff_le_add] at e

end
end TargetMagneticSupport

#print axioms TargetMagneticSupport.integrable
#print axioms TargetMagneticSupport.compare
#print axioms TargetMagneticSupport.log_compare
