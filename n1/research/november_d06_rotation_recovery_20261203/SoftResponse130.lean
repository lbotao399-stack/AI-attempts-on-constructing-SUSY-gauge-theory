import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Real.Sqrt

namespace D06R130SoftResponse

/-- The last held slot which can share a complete short read with the
first unheld slot on the inner-right of a collar. Doubled midpoint labels. -/
theorem left_inner_facing (l H D x y : ℤ)
    (hy : l+2*H+1 ≤ y) (hx : x ≤ l+2*H) (hread : y-x ≤ D) :
    l+2*H-D+1 ≤ x ∧ x ≤ l+2*H := by omega

theorem right_inner_facing (r H D x y : ℤ)
    (hy : y ≤ r-2*H-1) (hx : r-2*H ≤ x) (hread : x-y ≤ D) :
    r-2*H ≤ x ∧ x ≤ r-2*H+D-1 := by omega

theorem strip_separator (a D x y : ℤ)
    (hx : x ≤ a-1) (hy : a+D ≤ y) : D < y-x := by omega

theorem inert_midband (l H D x : ℤ) (hDH : D ≤ H)
    (hx1 : l-H ≤ x) (hx2 : x ≤ l+H) :
    l-2*H+D-1 < x ∧ x < l+2*H-D+1 := by omega

theorem strips_disjoint (l H D : ℤ) (hDH : D ≤ H) (hD : 0 ≤ D) :
    l-2*H+D-1 < l+2*H-D+1 := by omega

/-- Real scalar normalization of the full held/outer multiplicative factors. -/
theorem cancel_outer (num den outer held : ℝ)
    (hd : den ≠ 0) (ho : outer ≠ 0) (hh : held ≠ 0) :
    (num*outer*held)/(den*outer*held) = num/den := by
  field_simp

theorem covariance_ratio (f r c : ℝ) (hr : r ≠ 0) :
    (f*r+c)/r - f = c/r := by field_simp; ring

theorem variance_two (p a b : ℝ) :
    p*(a-(p*a+(1-p)*b))^2 + (1-p)*(b-(p*a+(1-p)*b))^2
    = p*(1-p)*(a-b)^2 := by ring

theorem odd_orientation (p f : ℝ) :
    p*(f-(p*f+(1-p)*(-f)))^2 + (1-p)*((-f)-(p*f+(1-p)*(-f)))^2
    = 4*p*(1-p)*f^2 := by ring

/-- On a good orbit r is the observed marginal density ratio. Swapping again
inverts r. The third expression is the exact one-half redraw squared response. -/
theorem two_way_covariance (r a b : ℝ) (hr : 0 < r) :
    (1/2 : ℝ) * ((1/(1+r))*(r*(b-a))^2/(r*(1+r))
      +(r/(1+r))*((1/r)*(a-b))^2/((1/r)*(1+1/r)))
    = r/(1+r)^2*(a-b)^2 := by
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hdr : 1+r ≠ 0 := by linarith
  have hdri : 1+1/r ≠ 0 := by
    have : 0 < (1:ℝ)/r := by positivity
    linarith
  field_simp
  ring

theorem odds_covariance_price (q r c : ℝ)
    (hq : 1 ≤ q) (hr : 0 < r) (hmax : r ≤ q) :
    c^2/(4*q^2) ≤ (1/2:ℝ)*c^2/(r*(1+r)) := by
  have hq0 : 0 < q := by linarith
  have hpos : 0 < r*(1+r) := by positivity
  have hden : r*(1+r) ≤ 2*q^2 := by
    have h1 := mul_le_mul_of_nonneg_right hmax (show 0 ≤ r from le_of_lt hr)
    have h2 := mul_le_mul_of_nonneg_left hmax (show 0 ≤ q from le_of_lt hq0)
    have h3 := mul_le_mul_of_nonneg_right hq (show 0 ≤ q from le_of_lt hq0)
    nlinarith
  have hqden : 0 < 4*q^2 := by positivity
  calc
    c^2/(4*q^2) ≤ (c^2/2)/(r*(1+r)) := by
      apply (div_le_div_iff₀ hqden hpos).2
      have h := mul_le_mul_of_nonneg_right hden (sq_nonneg c)
      nlinarith
    _ = (1/2:ℝ)*c^2/(r*(1+r)) := by ring

/-- An intermediate projection decomposes the two losses exactly. -/
theorem two_strip_loss (e g h : ℝ) :
    e-h = (e-g)+(g-h) := by ring

/-- Pointwise square expansion underlying conditional variance gap.
The cross term has weighted conditional mean zero before marginalization. -/
theorem variance_split_point (f g h : ℝ) :
    (f-h)^2 = (f-g)^2 + (g-h)^2 + 2*(f-g)*(g-h) := by ring

theorem observed_gain (loss full extra budget : ℝ)
    (he : 0 ≤ extra) (h1 : loss = full+extra) (h2 : loss ≤ budget) :
    full ≤ budget := by linarith

#print axioms left_inner_facing
#print axioms right_inner_facing
#print axioms strip_separator
#print axioms inert_midband
#print axioms strips_disjoint
#print axioms cancel_outer
#print axioms covariance_ratio
#print axioms variance_two
#print axioms odd_orientation
#print axioms two_way_covariance
#print axioms odds_covariance_price
#print axioms two_strip_loss
#print axioms variance_split_point
#print axioms observed_gain
end D06R130SoftResponse
