import TargetLocalNoise.Estimate
import Mathlib.Probability.Distributions.Gaussian.Real

/-! A single Gaussian coordinate, with arbitrary mean and possibly zero variance. Both exponentials are integrated before any maximization. -/

namespace TargetLocalNoise
noncomputable section
open Filter Topology MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
open ProbabilityTheory
open scoped NNReal
variable {I : Type*} [Fintype I] {G : I → Ω → ℝ}
variable {m v t b : ℝ}
def paired (x t : ℝ) := Real.exp (t*x) + Real.exp (-t*x)

theorem pair_nonneg (x t : ℝ) : 0 ≤ paired x t := add_nonneg
  (Real.exp_pos _).le (Real.exp_pos _).le

theorem pair_dom {x : ℝ} (t : ℝ) : Real.exp (t*|x|) ≤ paired x t := by
  unfold paired
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos h,mul_neg,neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

theorem paired_moment {X : Ω → ℝ} {c : ℝ} {w : ℝ≥0}
    (hx : μ.map X = gaussianReal c w) (hc : |c| ≤ m) (hw : (w:ℝ) ≤ v) (ht : 0 ≤ t) :
    Integrable (fun x => paired (X x) t) μ ∧
    (∫ x, paired (X x) t ∂μ) ≤ 2*Real.exp (m*t + v*t^2/2) := by
  have hne : NeZero μ := ⟨fun e => NeZero.ne (gaussianReal c w) (by simpa [e] using hx.symm)⟩
  have hi (u : ℝ) : Integrable (fun x => Real.exp (u * X x)) μ := by
    rw [← mgf_pos_iff,mgf_gaussianReal hx]
    exact Real.exp_pos _
  have hb (u : ℝ) (hu : |u| = t) :
      (∫ x, Real.exp (u * X x) ∂μ) ≤ Real.exp (m*t + v*t^2/2) := by
    change mgf X μ u ≤ _
    rw [mgf_gaussianReal hx,Real.exp_le_exp]
    have e : c*u ≤ m*t := (le_abs_self (c*u)).trans (by
      rw [abs_mul,hu]
      exact mul_le_mul_of_nonneg_right hc ht)
    rw [← sq_abs u,hu]
    exact add_le_add e (by gcongr)
  refine ⟨(hi t).add (hi (-t)),?_⟩
  unfold paired
  rw [integral_add (hi t) (hi (-t)),two_mul]
  exact add_le_add (hb _ (abs_of_nonneg ht)) (hb _ (by rw [abs_neg,abs_of_nonneg ht]))

end
end TargetLocalNoise

#print axioms TargetLocalNoise.paired
#print axioms TargetLocalNoise.pair_nonneg
#print axioms TargetLocalNoise.pair_dom
#print axioms TargetLocalNoise.paired_moment
