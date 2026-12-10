import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace D06R130SoftResponseReview

/-- Reversal of the normalized connected likelihood covariance.
The second orientation carries the reciprocal density ratio. -/
theorem reverse_connected (r f g c c' : ℝ) (hr : 0 < r)
    (hc : c = r*(g-f)) (hc' : c' = (f-g)/r) :
    c' = -c/r^2 := by
  rw [hc,hc']
  have hr0 : r ≠ 0 := ne_of_gt hr
  field_simp
  ring

/-- The exact two-way risk is the harmonic source-marginal overlap
times the squared score change. No fixed-point mass division. -/
theorem harmonic_risk (a b p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    (1/2:ℝ)*(p*(q/p*(b-a))^2/((q/p)*(1+q/p))
      + q*(p/q*(a-b))^2/((p/q)*(1+p/q)))
    = p*q/(p+q)*(a-b)^2 := by
  have hp0 : p ≠ 0 := ne_of_gt hp
  have hq0 : q ≠ 0 := ne_of_gt hq
  have hs0 : p+q ≠ 0 := by positivity
  have h1 : 1+q/p ≠ 0 := by positivity
  have h2 : 1+p/q ≠ 0 := by positivity
  field_simp
  ring

/-- Positive scale r identifies the conditional derivative of the
normalized marginal, rather than differentiating the unweighted ratio. -/
theorem marginal_derivative (Z Z' N N' f : ℝ) (hZ : 0 < Z)
    (hf : f = Z'/Z) :
    (N'*Z-N*Z')/Z^2 = (N' - f*N)/Z := by
  subst f
  have hz0 : Z ≠ 0 := ne_of_gt hZ
  field_simp

/-- The added fine-observation variance is nonnegative; both losses are
included in the full projection budget. -/
theorem full_layer_budget (e g h vo vp gain : ℝ)
    (h0 : h ≤ g) (h1 : vp ≤ e-g) (h2 : vo + gain = vp)
    (h3 : 0 ≤ vo) (h4 : 0 ≤ gain) :
    0 ≤ vo ∧ vo ≤ vp ∧ vp ≤ e-h := by
  exact ⟨h3,by linarith,by linarith⟩

#print axioms reverse_connected
#print axioms harmonic_risk
#print axioms marginal_derivative
#print axioms full_layer_budget
end D06R130SoftResponseReview
