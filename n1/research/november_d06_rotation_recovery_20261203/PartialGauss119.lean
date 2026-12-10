import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! D06 R119, finite reproducing-kernel, incidence, convex and log-price algebra.
The analytic AP seam/transfer/Fock correspondence is proved in the sibling note,
not represented by opaque axioms here. -/
namespace D06R119PartialGauss
open scoped BigOperators
open MeasureTheory Set

/-- A Haar reproducer bounded by D has the L1-to-point-evaluation bound.
    Haar/Peter–Weyl produces the concrete K in the text. -/
theorem point_eval_L1 {G : Type*} [MeasurableSpace G] (μ : Measure G)
    (K f : G → ℂ) (y : ℂ) (D : ℝ) (hK : ∀ x, ‖K x‖ ≤ D)
    (hf : Integrable (fun x => ‖f x‖) μ) (hy : y = ∫ x, K x * f x ∂μ) :
    ‖y‖ ≤ D * ∫ x, ‖f x‖ ∂μ := by
  rw [hy, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hf.const_mul D)
  exact Filter.Eventually.of_forall (fun x => by
    change ‖K x * f x‖ ≤ D*‖f x‖
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hK x) (norm_nonneg _))

theorem seam_dim : ∑ n ∈ Finset.range 25, (n+1)^2 = 5525 := by decide +kernel

/-- If A_p is the summed angles of links in p, then A_p≤U and ΣA_p≤4U.
This gives the important constant four, not sixteen, on the total-angle square. -/
theorem sparse_incidence {P : Type*} (ps : Finset P) (A : P → ℝ) (U : ℝ)
    (hA : ∀ p ∈ ps, 0 ≤ A p ∧ A p ≤ U) (hU : 0 ≤ U)
    (hdeg : ∑ p ∈ ps, A p ≤ 4*U) : ∑ p ∈ ps, (A p)^2 ≤ 4*U^2 := by
  calc
    _ ≤ ∑ p ∈ ps, U*A p := Finset.sum_le_sum fun p hp => by
      simpa [pow_two] using mul_le_mul_of_nonneg_right (hA p hp).2 (hA p hp).1
    _ = U * ∑ p ∈ ps, A p := (Finset.mul_sum ..).symm
    _ ≤ U*(4*U) := mul_le_mul_of_nonneg_left hdeg hU
    _ = _ := by ring

/-- Exact real interpolation/extrapolation at q=−1: if V(t)+Ht²/2 is convex
    then its midpoint chord controls the inverse Wilson multiplier. -/
theorem symmetric_curvature (V : ℝ → ℝ) (H : ℝ)
    (hc : ConvexOn ℝ univ (fun t : ℝ => V t + H*t^2/2)) :
    2*V 0 - V 1 - V (-1) ≤ H := by
  have h := hc.2 (Set.mem_univ (-1:ℝ)) (Set.mem_univ (1:ℝ))
    (show 0 ≤ (1/2:ℝ) by norm_num) (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)
  norm_num [smul_eq_mul] at h
  linarith

theorem signed_TV {A S ε w : ℝ} (h : 0 ≤ A-S) (h' : A-S ≤ ε) (hw : 0 ≤ w) :
    0 ≤ w*A-w*S ∧ w*A-w*S ≤ w*ε := by
  rw [← mul_sub]; exact ⟨mul_nonneg hw h,mul_le_mul_of_nonneg_left h' hw⟩

theorem inv_log_price {V₀ Vp Vm H : ℝ} (h : 2*V₀-Vp-Vm ≤ H) :
    Real.exp (V₀-Vp) ≤ Real.exp H * Real.exp (Vm-V₀) := by
  rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith

theorem pct_medium (d : ℝ) (hd : 0 ≤ d) (h : d ≤ 43/100) :
    2*(101/100*d)^2 ≤ 88/100*d := by
  have h' := mul_nonneg hd (sub_nonneg.mpr h); nlinarith

/-- Quadratic localization along all marked-vertex geodesics: with nonnegative
    first variation, bounded second variation suffices on the chosen cap. -/
theorem cap_density {V₀ V₁ deriv curvature δ β k : ℝ} (hderiv : 0 ≤ deriv)
    (hrem : V₀ + deriv - curvature/2 ≤ V₁) (hcurv : curvature ≤ 48*β*δ^2*k) :
    Real.exp V₀ ≤ Real.exp (24*β*δ^2*k) * Real.exp V₁ := by
  rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith

theorem two_endpoint_square (a b : ℝ) : (a+b)^2 ≤ 2*(a^2+b^2) := by
  nlinarith [sq_nonneg (a-b)]

#print axioms cap_density
#print axioms two_endpoint_square
#print axioms point_eval_L1
#print axioms seam_dim
#print axioms sparse_incidence
#print axioms symmetric_curvature
#print axioms signed_TV
#print axioms inv_log_price
#print axioms pct_medium
end D06R119PartialGauss
