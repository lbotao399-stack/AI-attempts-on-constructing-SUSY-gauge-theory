import D4Bridge.ShearDerivative
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Compute the one-parameter orbit by differentiating along the real axis. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {E : Type} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
    {f : ℝ → E} (hc : Continuous f) (hz : f 0 = 1) (hp : ∀ x y, f (x+y) = f x * f y)

include hc hz hp in
theorem shear_exponential (x : ℝ) : f x = NormedSpace.exp ℝ (x • deriv f 0) := by
  let X := deriv f 0
  let u (t : ℝ) := f t * NormedSpace.exp ℝ (t • (-X))
  have du (t : ℝ) : HasDerivAt u 0 t := by
    have d : HasDerivAt f (f t * X) t := orbit_derivative hc hz hp t
    have j := d.mul (hasDerivAt_exp_smul_const' (-X) t)
    simpa only [u,neg_mul,mul_neg,mul_assoc,add_neg_cancel] using j
  have e := is_const_of_deriv_eq_zero (fun t => (du t).differentiableAt)
    (fun t => (du t).deriv) (-x) 0
  have r := congrArg (fun z => f x * z) e
  simp only [u,hz,zero_smul,NormedSpace.exp_zero,mul_one,neg_smul,smul_neg,
    neg_neg,neg_zero,← mul_assoc,← hp x,add_neg_cancel,one_mul] at r
  exact r.symm

#print axioms XuGap.NativeSchwartz.shear_exponential
end XuGap.NativeSchwartz
