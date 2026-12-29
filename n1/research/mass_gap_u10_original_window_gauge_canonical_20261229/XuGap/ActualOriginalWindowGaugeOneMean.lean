import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Tactic.Ring
namespace XuGap
open MeasureTheory
/-- Exact centered one-component Gaussian mean, by the true
Lebesgue sign reflection (not an independently assumed mean). -/
theorem actualWindowGaussianOneMean (q:ℝ):
    (∫ x:ℝ,x*Real.exp (-(q/2)*x^2))=0:=by
  let f:=fun x:ℝ=>x*Real.exp (-(q/2)*x^2)
  have h:=integral_neg_eq_self (f:=f) (volume:Measure ℝ)
  have he:∀ x:ℝ,f (-x)=-f x:=by
    intro x
    dsimp [f]
    rw [neg_sq]
    ring
  simp_rw [he] at h
  rw [integral_neg] at h
  change (∫ x,f x)=0
  linarith
#print axioms actualWindowGaussianOneMean
end XuGap
