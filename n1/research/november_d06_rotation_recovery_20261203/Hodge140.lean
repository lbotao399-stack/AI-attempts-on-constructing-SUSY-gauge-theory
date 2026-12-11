import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
namespace D06Hodge140

/-- Fourth moment of the diagonal sign cube, after discarding odd monomials. -/
theorem signFourth (x y z w : ℝ) :
 ((x+y+z+w)^4+(x+y+z-w)^4+(x+y-z+w)^4+(x+y-z-w)^4+
  (x-y+z+w)^4+(x-y+z-w)^4+(x-y-z+w)^4+(x-y-z-w)^4) / 8 =
  3*(x^2+y^2+z^2+w^2)^2-2*(x^4+y^4+z^4+w^4) := by ring

/-- The equal-radius cosine difference has harmonic quartic H4/4, not H4. -/
theorem calibratedFourth (S T : ℝ) :
  (4*S-(3*T-2*S))/24 = (S-T/2)/4 := by ring

/-- The difference-of-heats is nonnegative, bounded above separately by high
and low frequency envelopes; the energies are stochastic. -/
theorem twoClockBounds (s t u : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (hu : 0 ≤ u) :
  let w := Real.exp (-(s*u))-Real.exp (-(t*u))
  0 ≤ w ∧ w ≤ Real.exp (-(s*u)) ∧ w ≤ t*u := by
  dsimp
  have h₁ := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hst hu))
  have h₂ := Real.exp_pos (-(t*u))
  have h₃ : Real.exp (-(s*u)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs hu))
  have h₄ := Real.add_one_le_exp (-(t*u))
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Algebra in expansion of the genuine normalized mass-shift weight:
after subtracting its centered tangent, the numerator is quadratic apart
from the two controlled raw Taylor residuals rx and rm. -/
theorem massWeightRemainder (e x m rx rm : ℝ) :
  (1+e*x+rx)-(1+e*m+rm)*(1+e*(x-m)) =
    rx-rm-e*(x-m)*(e*m+rm) := by ring

/-- This residual carries no inverse power of the perturbation other than the
one explicitly used to read the linear response. -/
theorem normalizedResidual (z err B : ℝ) (hz : 1/2 ≤ z) (hb : 0 ≤ B)
    (h : |err| ≤ B) : |err/z| ≤ 2*B := by
  have hz' : 0 < z := by linarith
  rw [abs_div, abs_of_pos hz', div_le_iff₀ hz']
  nlinarith [mul_nonneg hb (show 0 ≤ z - 1/2 by linarith)]

/-- A single K eigenvalue equals half the stationary squared increment
without assuming any sign of an off-diagonal covariance. -/
theorem stationaryIncrement (v c : ℝ) : (v+v-2*c)/2=v-c := by ring

/-- The exact calibration incl. physical and Fourier-source normalization. -/
theorem quarticPrice (a p h : ℝ) (ha : a ≠ 0) (hp : p ≠ 0) :
    4/p^4/a^2*((a*p)^4*h/4)=a^2*h := by field_simp

#print axioms signFourth
#print axioms calibratedFourth
#print axioms twoClockBounds
#print axioms massWeightRemainder
#print axioms normalizedResidual
#print axioms stationaryIncrement
#print axioms quarticPrice
end D06Hodge140
