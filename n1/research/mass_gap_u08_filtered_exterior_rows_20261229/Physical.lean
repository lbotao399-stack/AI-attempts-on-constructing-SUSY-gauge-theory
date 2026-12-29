import ExteriorRead.Integrated
import ExteriorRead.Odd

/-! Bound both filtered readings with the mass m = a ρ of the original
law, the compensated scalar Z, and the odd Taylor coordinate. -/
namespace ExteriorRead
open MeasureTheory

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The signed complete sum with an odd number of lines has zero
constant term. Every term in the first derivative is compulsory. -/
structure Response (β ρ C o : ℝ) where
  vacuum : ℝ
  value : ℝ
  first : ℝ
  tail : ℝ
  major : ℝ
  coeff : ℕ → ℝ
  division : value = vacuum*o
  lower : 1/2 ≤ vacuum
  identity : value = ρ*first + tail
  first_price : first ≤ C*β
  series : HasSum (fun j => coeff j * ρ^(j+2)) tail
  majorized : HasSum (fun j => |coeff j| * (Real.sqrt ρ)^(j+2)) major
  small : major ≤ 1

theorem response_price_odd {β ρ C o : ℝ} (W : Response β ρ C o)
    (hb : 1 ≤ β) (hρ : 0 ≤ ρ) (hr : ρ ≤ 1) (ho : 0 ≤ o) :
    o ≤ 2*(C+1)*(β*ρ) :=
  odd_price W.lower ho hρ hb W.division W.identity W.first_price
    (tail_series hρ hr W.coeff W.series W.majorized W.small)

theorem cancel_mass {a ρ R β d M y : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (h : a*ρ*y ≤ (3*d+1)*R^2*(M*(β*ρ))) :
    y ≤ (3*d+1)*M*(R^2*β/a) := by
  apply le_of_mul_le_mul_left _ (mul_pos ha hρ)
  apply h.trans
  exact le_of_eq (by field_simp; ring)

/-- Input equalities and the first-order bound are stated on the actual
odd linear reading, without changing the measure for any endpoint. -/
theorem filtered_prices {x y n o : Ω → ℝ} {a ρ R β d M C t : ℝ}
    (hx : Integrable x μ) (hy : Integrable y μ) (hn : Integrable n μ) (ho : Integrable o μ)
    (ha : 0 < a) (hρ : 0 < ρ) (hr : ρ ≤ 1) (hb : 1 ≤ β)
    (hd : 0 ≤ d) (hR : 0 ≤ R) (ht : 0 ≤ t) (hs : t^2 = R^2*(2*d*β/a))
    (hM : 2*(C+1) ≤ M) (hu : (∫ w, n w ∂μ) ≤ M)
    (W : Response β ρ C (∫ w, o w ∂μ))
    (hw : ∀ᵐ w ∂μ, Nonempty (OnDraw (a*ρ) d R (n w) (o w) (x w) (y w))) :
    (∫ w, x w ∂μ) ≤ M*t ∧ (∫ w, y w ∂μ) ≤ (3*d+1)*M*(R^2*β/a) := by
  have hm := mul_pos ha hρ
  have hp : 0 < β*ρ := mul_pos (lt_of_lt_of_le zero_lt_one hb) hρ
  have hv : 0 ≤ ∫ w, o w ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [hw] with w h
    obtain ⟨D⟩ := h
    exact (draw_prices D hm.le hR).2.1
  have hv' := (response_price_odd W hb hρ.le hr hv).trans
    (mul_le_mul_of_nonneg_right hM hp.le)
  obtain ⟨h₁,h₂⟩ := measured_prices hx hy hn ho ht hp hm hd hR
    (physical_one ha hs) hu hv' hw
  exact ⟨h₁, cancel_mass ha hρ h₂⟩

end ExteriorRead

#print axioms ExteriorRead.Response
#print axioms ExteriorRead.response_price_odd
#print axioms ExteriorRead.cancel_mass
#print axioms ExteriorRead.filtered_prices
