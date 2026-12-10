import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Exact finite algebra and the angular Legendre minimum given a sine secant MVT witness for the
actual R120 radial Levy estimate. Spectral inversion, strong-resolvent and
interacting thermal estimates are proved analytically, not axiomatized here. -/
namespace D06R120Rate

/-- The flux identity for the real and imaginary parts of a scalar ODE. -/
theorem flux_conservation (u v up vp A : ℝ) :
    up*vp + u*(A*v) - vp*up - v*(A*u) = 0 := by ring

/-- Differentiated third-order invariant when y''=V y. -/
theorem absolute_square_ode (u v up vp V Vp : ℝ) :
    6*(up*(V*u)+vp*(V*v))+2*(u*(Vp*u+V*up)+v*(Vp*v+V*vp))
    = 4*V*(2*(u*up+v*vp))+2*Vp*(u^2+v^2) := by ring

/-- Exact coefficient multiplier from the differential equation, not from a
real-positive representation assumed at imaginary index. -/
theorem frobenius_multiplier (k tau : ℝ) (hk : 0<k) :
    ((2*k)^3+4*tau^2*(2*k))*((2*k-1)/(2*k*(k^2+tau^2)))=8*k-4 := by
  have h : 0<k^2+tau^2 := by positivity
  field_simp
  ring

theorem product_grows (b k tau P : ℝ) (hp : 0≤P) (h : 0<k^2+tau^2)
    (hbk : k^2+tau^2≤b^2) : P ≤ P*b^2/(k^2+tau^2) := by
  apply (le_div_iff₀ h).2
  exact mul_le_mul_of_nonneg_left hbk hp

theorem product_tail (b k tau P : ℝ) (hp : 0≤P) (h : 0<k^2+tau^2)
    (hbk : 4*b^2≤k^2+tau^2) : P*b^2/(k^2+tau^2) ≤ P/4 := by
  apply (div_le_iff₀ h).2
  nlinarith [mul_nonneg hp (sub_nonneg.mpr hbk)]

theorem stieltjes_jump_numerator (x y t : ℝ) :
    (y*t)*(x+t)-(x*t)*y = y*t^2 := by ring

/-- The missing scalar secant witness is the ordinary sine mean value theorem.
    Both orientations are covered; the minimum is attained by the next lemma. -/
theorem angular_saddle (v w c : ℝ) (hv : v ∈ Set.Icc 0 Real.pi)
    (hc : c ∈ Set.Icc 0 Real.pi) (ho : (v≤c ∧ c≤w) ∨ (w≤c ∧ c≤v))
    (hsec : Real.sin w - Real.sin v = (w-v)*Real.cos c) :
    2*Real.sin w ≤ 2*(Real.sin v-v*Real.cos v)+2*w*Real.cos v := by
  rcases ho with ⟨h1,h2⟩|⟨h1,h2⟩
  · have hs := Real.cos_le_cos_of_nonneg_of_le_pi hv.1 hc.2 h1
    nlinarith [mul_nonneg (sub_nonneg.mpr (h1.trans h2)) (sub_nonneg.mpr hs)]
  · have hs := Real.cos_le_cos_of_nonneg_of_le_pi hc.1 hv.2 h2
    nlinarith [mul_nonneg (sub_nonneg.mpr (h1.trans h2)) (sub_nonneg.mpr hs)]

theorem saddle_attained (v : ℝ) :
    2*(Real.sin v-v*Real.cos v)+2*v*Real.cos v=2*Real.sin v := by ring

theorem scaled_sine_resolvent (a k : ℝ) (ha : 0<a) (h : a ≠ 1) :
    k^2/((k^2+1)*(k^2+a^2)) =
     (1/(k^2+1)-a^2/(k^2+a^2))/(1-a^2) := by
  have hk : 0<k^2+1 := by positivity
  have hka : 0<k^2+a^2 := by positivity
  have h0 : 1-a^2 ≠ 0 := by
    have hp : 0<a+1 := by linarith
    intro h0
    have : (a-1)*(a+1)=0 := by nlinarith
    rcases mul_eq_zero.mp this with he|he
    · exact h (by linarith)
    · linarith
  field_simp
  ring

theorem centered_clock_coefficients :
    (2:ℚ)*(1/8)/3=1/12 ∧ 6*(1/16)/5=(3/40:ℚ) ∧
      24*(5/128)/7=(15/112:ℚ) := by norm_num

theorem squared_window_margins :
    (8:ℚ)*(38782/100000)>3 ∧ (8:ℚ)*(50289/100000)>4 ∧
      (8:ℚ)*(375012/1000000)>3 := by norm_num

#print axioms flux_conservation
#print axioms absolute_square_ode
#print axioms frobenius_multiplier
#print axioms product_grows
#print axioms product_tail
#print axioms stieltjes_jump_numerator
#print axioms angular_saddle
#print axioms saddle_attained
#print axioms scaled_sine_resolvent
#print axioms centered_clock_coefficients
#print axioms squared_window_margins

end D06R120Rate
