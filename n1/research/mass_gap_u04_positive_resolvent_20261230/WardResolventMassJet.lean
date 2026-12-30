import XuGap.WardResolventRamp
import XuGap.WardResolventScale
import XuGap.WardResolventMass

/-!
# Exact changes of parameter and scalar derivative

The squared mass derivative of the path at the origin is exactly
the difference of the two squared physical masses.
-/

noncomputable section
open XuGap.WardGram
namespace XuGap.WardResolvent

def path (m t x : ℝ) := testMass m (scale t ((1+t^2)*x))

theorem path_zero (m t : ℝ) : path m t 0 = testMass m t := by
  rw [path,mul_zero,scale_zero]

theorem path_sq (m t x : ℝ) : path m t x ^ 2 =
    (m^2+t^2 * Real.exp ((1+t^2)*x)) / (1+t^2 * Real.exp ((1+t^2)*x)) := by
  rw [path,testMass,Real.sq_sqrt (by positivity),scale_sq]

theorem path_deriv (m t : ℝ) :
    HasDerivAt (fun x => path m t x ^ 2) (testMass m t ^ 2 - m^2) 0 := by
  have h := (((hasDerivAt_id' (0:ℝ)).const_mul (1+t^2)).exp).const_mul (t^2)
  simp_rw [path_sq]
  rw [testMass,Real.sq_sqrt (by positivity)]
  convert (h.const_add (m^2)).div (h.const_add 1) (by positivity) using 1
  rw [mul_zero,Real.exp_zero]
  field_simp
  ring

theorem log_factor (N : ℕ) (t : ℝ) :
    Real.log (factor N t) = (N:ℝ)/4 * Real.log (1+t^2) := by
  have h := congrArg Real.log (factor_four N t)
  rw [Real.log_pow,Real.log_pow] at h
  push_cast at h
  linarith

theorem log_factor_deriv (N : ℕ) (t : ℝ) :
    HasDerivAt (fun x => Real.log (factor N (scale t x)))
      ((N:ℝ)/4 * mix t) 0 := by
  have h := (((Real.hasDerivAt_exp 0).const_mul (t^2)).const_add 1).log (by positivity)
  simp_rw [log_factor,scale_sq]
  simpa only [Real.exp_zero,mul_one,mix] using h.const_mul ((N:ℝ)/4)

#print axioms XuGap.WardResolvent.path
#print axioms XuGap.WardResolvent.path_zero
#print axioms XuGap.WardResolvent.path_sq
#print axioms XuGap.WardResolvent.path_deriv
#print axioms XuGap.WardResolvent.log_factor
#print axioms XuGap.WardResolvent.log_factor_deriv

end XuGap.WardResolvent
