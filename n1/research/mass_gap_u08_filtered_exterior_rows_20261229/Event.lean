import ExteriorRead.Physical

/-! The single filtered column is square integrable after
normalization by the uncut output norm, with that same norm as weight. -/

namespace ExteriorRead
open MeasureTheory

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

theorem divided_single {m x d R n o : ℝ}
    (hn : 0 < n) (h : m*x^2 ≤ 2*d*R^2*n*o) :
    m * (x^2/n) ≤ 2*d*R^2*o := by
  rw [← mul_div_assoc, div_le_iff₀ hn]
  linarith

theorem divided_mean {m d R M β ρ : ℝ} {x y n o : Ω → ℝ}
    (hi : Integrable (fun w => (x w)^2 / n w) μ) (ho : Integrable o μ)
    (hm : 0 < m) (hr : 0 ≤ R) (hd : 0 ≤ d)
    (hv : (∫ w, o w ∂μ) ≤ M*(β*ρ))
    (hw : ∀ᵐ w ∂μ, Nonempty (OnDraw m d R (n w) (o w) (x w) (y w))) :
    m*(∫ w, (x w)^2 / n w ∂μ) ≤ 2*d*R^2*(M*(β*ρ)) := by
  have hh : ∀ᵐ w ∂μ, m * ((x w)^2 / n w) ≤ 2*d*R^2*o w := by
    filter_upwards [hw] with w h
    obtain ⟨D⟩ := h
    exact divided_single D.positive (draw_prices D hm.le hr).2.2.1
  have h := integral_mono_ae (hi.const_mul m) (ho.const_mul (2*d*R^2)) hh
  change (∫ w, m * ((x w)^2 / n w) ∂μ) ≤ ∫ w, 2*d*R^2*o w ∂μ at h
  rw [integral_const_mul, integral_const_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left hv (by positivity))

theorem mean_square {z w t : ℝ} (hw : 0 < w) (h : ∀ c : ℝ, 2*c*z ≤ t+c^2*w) :
    z^2 ≤ t*w := by
  have hh := mul_le_mul_of_nonneg_right (h (z/w)) hw.le
  have h₁ : 2 * (z / w) * z * w = 2 * z^2 := by field_simp; ring
  have h₂ : (t + (z / w)^2 * w) * w = t*w + z^2 := by field_simp; ring
  rw [h₁,h₂] at hh
  linarith

/-- Quadratic Young inequality with a parameter that can be chosen
after integration, including on events with arbitrarily small mass. -/
theorem weighted_mean {n x : Ω → ℝ}
    (hx : Integrable x μ) (hn : Integrable n μ)
    (hi : Integrable (fun w => (x w)^2 / n w) μ)
    (hp : ∀ᵐ w ∂μ, 0 < n w) (hN : 0 < ∫ w, n w ∂μ) :
    (∫ w, x w ∂μ)^2 ≤ (∫ w, (x w)^2 / n w ∂μ) * ∫ w, n w ∂μ := by
  apply mean_square hN
  intro c
  have hh : ∀ᵐ w ∂μ, 2*c*x w ≤ (x w)^2/n w + c^2*n w := by
    filter_upwards [hp] with w hw
    rw [← sub_le_iff_le_add, le_div_iff₀ hw]
    nlinarith [sq_nonneg (x w-c*n w)]
  have h := integral_mono_ae (hx.const_mul (2*c)) (hi.add (hn.const_mul (c^2))) hh
  change (∫ w, 2*c*x w ∂μ) ≤ ∫ w, (x w)^2/n w + c^2*n w ∂μ at h
  rwa [integral_const_mul, integral_add hi (hn.const_mul (c^2)), integral_const_mul] at h

end ExteriorRead

#print axioms ExteriorRead.divided_single
#print axioms ExteriorRead.divided_mean
#print axioms ExteriorRead.mean_square
#print axioms ExteriorRead.weighted_mean
