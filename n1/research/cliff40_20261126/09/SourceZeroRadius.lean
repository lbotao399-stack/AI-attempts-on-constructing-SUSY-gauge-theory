import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

open MeasureTheory
open scoped ENNReal

namespace SourceZeroRadius

variable {α : Type*} [MeasurableSpace α] (μ : Measure α)

/-- A nonnegative harmonic deficit bounds each Fourier integral whenever
the phase has norm at most one. The analytic Fourier identification is separate. -/
theorem deficit_fourier_bound (f : α → ℝ) (phase : α → ℂ)
    (hf : Integrable f μ) (hg : Integrable (fun x => (f x : ℂ) * phase x) μ)
    (hn : ∀ᵐ x ∂μ, 0 ≤ f x) (hp : ∀ᵐ x ∂μ, ‖phase x‖ ≤ 1) :
    ‖∫ x, (f x : ℂ) * phase x ∂μ‖ ≤ ∫ x, f x ∂μ := by
  calc
    _ ≤ ∫ x, ‖(f x : ℂ) * phase x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ _ := integral_mono_ae hg.norm hf (by
      filter_upwards [hn,hp] with x hx hy
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
      simpa using mul_le_mul_of_nonneg_left hy hx)

/-- Finite energy density lower bound transfers nonnegative second moments. -/
theorem weighted_square_lower (O w : α → ℝ) (a c : ℝ)
    (hO : Integrable (fun x => (O x-c)^2) μ)
    (hW : Integrable (fun x => w x * (O x-c)^2) μ)
    (hw : ∀ᵐ x ∂μ, a ≤ w x) :
    a * (∫ x, (O x-c)^2 ∂μ) ≤ ∫ x, w x * (O x-c)^2 ∂μ := by
  rw [← integral_const_mul]
  apply integral_mono_ae (hO.const_mul a) hW
  filter_upwards [hw] with x hx
  exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)

/-- Applying the universal bound on all mean-centered squares to the actual
conditional mean; no disintegration or group-Haar identity is postulated here. -/
theorem conditional_variance_bound (O w : α → ℝ) (A0 c : ℝ)
    (hO : Integrable (fun x => (O x-c)^2) μ)
    (hW : Integrable (fun x => w x * (O x-c)^2) μ)
    (hw : ∀ᵐ x ∂μ, Real.exp (-A0) ≤ w x)
    (hHaar : (1:ℝ)/4 ≤ ∫ x, (O x-c)^2 ∂μ) :
    Real.exp (-A0)/4 ≤ ∫ x, w x * (O x-c)^2 ∂μ := by
  calc
    _ = Real.exp (-A0) * (1/4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hHaar (Real.exp_pos _).le
    _ ≤ _ := weighted_square_lower μ O w _ _ hO hW hw

/-- Radius consequence of the Fourier coefficient price. -/
theorem variance_radius (D v r : ℝ) (hv : 0 < v) (hr : 0 < r)
    (h : v * r^2 / 4 ≤ r * D / 2) :
    r ≤ 2 * D / v := by
  apply (le_div_iff₀ hv).2
  have h' : r * (v*r - 2*D) ≤ 0 := by nlinarith
  have h'' : v*r - 2*D ≤ 0 := nonpos_of_mul_nonpos_right h' hr
  linarith

/-- The explicit physical plaquette bound after the finite-energy invoice. -/
theorem physical_radius (A0 v r : ℝ) (hv : Real.exp (-A0)/4 ≤ v) (hr : 0 < r)
    (h : v * r^2 / 4 ≤ r) :
    r ≤ 16 * Real.exp A0 := by
  have hv0 : 0 < v := lt_of_lt_of_le (by positivity) hv
  have hh : r ≤ 4 / v := by
    have h2 := variance_radius 2 v r hv0 hr (by linarith)
    norm_num at h2
    exact h2
  have hh2 : 4/v ≤ 16 * Real.exp A0 := by
    apply (div_le_iff₀ hv0).2
    have hmul := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 16 * Real.exp A0)
    have hid : 16 * Real.exp A0 * (Real.exp (-A0)/4) = 4 := by
      rw [Real.exp_neg]
      field_simp
      <;> norm_num
    linarith
  exact hh.trans hh2

#print axioms deficit_fourier_bound
#print axioms weighted_square_lower
#print axioms conditional_variance_bound
#print axioms variance_radius
#print axioms physical_radius
end SourceZeroRadius
