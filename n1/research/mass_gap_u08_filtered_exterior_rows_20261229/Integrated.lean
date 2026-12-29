import ExteriorRead.Draw
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Pass from the two pointwise budgets to a single integral.
Integrability and measurability are required for the scalar
readings only. No measurable choice of a normal form is required. -/
namespace ExteriorRead
open MeasureTheory

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {x y n o : Ω → ℝ} {t b M m d R : ℝ}

theorem linear_price (hx : Integrable x μ) (hn : Integrable n μ) (ho : Integrable o μ)
    (ht : 0 ≤ t) (hb : 0 < b)
    (h : ∀ᵐ w ∂μ, 2*b*x w ≤ t * (b*n w+o w))
    (hu : (∫ w, n w ∂μ) ≤ M) (hv : (∫ w, o w ∂μ) ≤ M*b) :
    (∫ w, x w ∂μ) ≤ M*t := by
  have h₁ := integral_mono_ae (hx.const_mul (2*b)) (((hn.const_mul b).add ho).const_mul t) h
  change (∫ w, 2*b*x w ∂μ) ≤ ∫ w, t*(b*n w+o w) ∂μ at h₁
  rw [integral_const_mul, integral_const_mul, integral_add (hn.const_mul b) ho,
    integral_const_mul] at h₁
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*b)
  apply h₁.trans
  have h₂ := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hu hb.le) hv) ht
  linarith

theorem measured_prices (hx : Integrable x μ) (hy : Integrable y μ)
    (hn : Integrable n μ) (ho : Integrable o μ)
    (ht : 0 ≤ t) (hb : 0 < b) (hm : 0 < m) (hd : 0 ≤ d) (hr : 0 ≤ R)
    (hc : 2*d*R^2*b ≤ m*t^2) (hu : (∫ w, n w ∂μ) ≤ M) (hv : (∫ w, o w ∂μ) ≤ M*b)
    (hw : ∀ᵐ w ∂μ, Nonempty (OnDraw m d R (n w) (o w) (x w) (y w))) :
    (∫ w, x w ∂μ) ≤ M*t ∧ m*(∫ w, y w ∂μ) ≤ (3*d+1)*R^2*(M*b) := by
  constructor
  · apply linear_price hx hn ho ht hb _ hu hv
    filter_upwards [hw] with w h
    obtain ⟨D⟩ := h
    obtain ⟨h₁, h₂, h₃, _⟩ := draw_prices D hm.le hr
    exact compare_single hm ht hb.le h₁ h₂ h₃ hc
  · have hg : ∀ᵐ w ∂μ, m*y w ≤ (3*d+1)*R^2*o w := by
      filter_upwards [hw] with w h
      obtain ⟨D⟩ := h
      exact (draw_prices D hm.le hr).2.2.2
    have h := integral_mono_ae (hy.const_mul m) (ho.const_mul ((3*d+1)*R^2)) hg
    change (∫ w, m*y w ∂μ) ≤ ∫ w, (3*d+1)*R^2*o w ∂μ at h
    rw [integral_const_mul, integral_const_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left hv (by positivity))

end ExteriorRead

#print axioms ExteriorRead.linear_price
#print axioms ExteriorRead.measured_prices
