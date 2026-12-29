import ExteriorRead.Physical

/-! Positive contact multipliers on the same histories. The exceptional
term uses the full variation, the principal term only the odd weight.
The argument never divides by the total mass of the odd subsets. -/
namespace ExteriorRead
open MeasureTheory

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {z n o r x y : Ω → ℝ}

theorem split_contact {v f w h u : ℝ} (hv : 0 ≤ v) (hf : v ≤ f)
    (hu : 0 ≤ u) (ha : w ≤ h+u) :
    w*v ≤ h*v+u*f := by
  have h₁ := mul_le_mul_of_nonneg_right ha hv
  have h₂ := mul_le_mul_of_nonneg_left hf hu
  linarith

/-- r is already in the full variation measure, for instance
a site-variance majorant multiplied by the pointwise envelope. -/
theorem contact_price (hi : Integrable (fun a => z a*o a) μ)
    (ho : Integrable o μ) (hr : Integrable r μ) {A B C b : ℝ}
    (hA : 0 ≤ A) (hs : ∀ᵐ a ∂μ, z a*o a ≤ A*o a+r a)
    (hp : (∫ a, o a ∂μ) ≤ B*b) (hq : (∫ a, r a ∂μ) ≤ C*b) :
    (∫ a, z a*o a ∂μ) ≤ (A*B+C)*b := by
  have h := integral_mono_ae hi ((ho.const_mul A).add hr) hs
  change (∫ a, z a*o a ∂μ) ≤ ∫ a, A*o a+r a ∂μ at h
  rw [integral_add (ho.const_mul A) hr, integral_const_mul] at h
  linarith [mul_le_mul_of_nonneg_left hp hA]

/-- The same multiplier can contain all unfiltered contacts on a
fixed sublist. It may be correlated with both spectral endpoints. -/
theorem weighted_prices {m d R b t M : ℝ}
    (hx : Integrable (fun a => z a*x a) μ) (hy : Integrable (fun a => z a*y a) μ)
    (hn : Integrable (fun a => z a*n a) μ) (ho : Integrable (fun a => z a*o a) μ)
    (ht : 0 ≤ t) (hb : 0 < b) (hm : 0 < m) (hd : 0 ≤ d) (hr : 0 ≤ R)
    (hz : ∀ᵐ a ∂μ, 0 ≤ z a)
    (hc : 2*d*R^2*b ≤ m*t^2)
    (hu : (∫ a, z a*n a ∂μ) ≤ M) (hv : (∫ a, z a*o a ∂μ) ≤ M*b)
    (hw : ∀ᵐ a ∂μ, Nonempty (OnDraw m d R (n a) (o a) (x a) (y a))) :
    (∫ a, z a*x a ∂μ) ≤ M*t ∧ m*(∫ a, z a*y a ∂μ) ≤ (3*d+1)*R^2*(M*b) := by
  constructor
  · apply linear_price hx hn ho ht hb _ hu hv
    filter_upwards [hw, hz] with a ha hza
    obtain ⟨D⟩ := ha
    obtain ⟨h₁,h₂,h₃,_⟩ := draw_prices D hm.le hr
    have h := mul_le_mul_of_nonneg_left (compare_single hm ht hb.le h₁ h₂ h₃ hc) hza
    linarith
  · have hg : ∀ᵐ a ∂μ, m*(z a*y a) ≤ (3*d+1)*R^2*(z a*o a) := by
      filter_upwards [hw, hz] with a ha hza
      obtain ⟨D⟩ := ha
      have h := mul_le_mul_of_nonneg_left (draw_prices D hm.le hr).2.2.2 hza
      linarith
    have h := integral_mono_ae (hy.const_mul m) (ho.const_mul ((3*d+1)*R^2)) hg
    change (∫ a, m*(z a*y a) ∂μ) ≤ ∫ a, (3*d+1)*R^2*(z a*o a) ∂μ at h
    rw [integral_const_mul, integral_const_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left hv (by positivity))

end ExteriorRead

#print axioms ExteriorRead.split_contact
#print axioms ExteriorRead.contact_price
#print axioms ExteriorRead.weighted_prices
