import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace D06WardComb145

/-- Reciprocal character factors; the intrinsic sum v+w is the coefficient 2cos. -/
theorem conjugate_factor {K : Type*} [CommRing K] (z v w : K) (h : v*w=1) :
    z^2 - (v+w)*z + 1 = (z-v)*(z-w) := by
  calc
    _ = z^2 - (v+w)*z + v*w := by rw [h]
    _ = _ := by ring

/-- The real success parameter on both the forward and reciprocal thermal interval. -/
theorem parameter_bounds (c t : ℝ) (h : 1/2 ≤ c) (hc : c ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 2) :
    0 ≤ (1-2*c*t+t^2)/4 ∧ (1-2*c*t+t^2)/4 ≤ 1 := by
  constructor
  · nlinarith [sq_nonneg (1-t), mul_nonneg (sub_nonneg.mpr hc) ht]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht') ht,
      mul_nonneg (sub_nonneg.mpr h) ht]

theorem forward_parameter (c t : ℝ) (hc : c ≤ 1) (ht : 0 ≤ t) (hq : t ≤ 1/4) :
    9/64 ≤ (1-2*c*t+t^2)/4 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) ht,
    mul_nonneg (show 0 ≤ 1/4-t by linarith) (show 0 ≤ 7/4-t by linarith)]

/-- Markov at r=16d on the finite failure mass. -/
theorem cdf_floor (d failure mean : ℝ) (hd : 0 < d)
    (hm : (16*d)*failure ≤ mean) (he : mean ≤ 8*d) : 1/2 ≤ 1-failure := by
  by_contra! h
  nlinarith [mul_pos hd (show 0 < failure-1/2 by linarith)]

/-- Degree and reverse-time guard for all nonempty terminal combs. -/
theorem degree_guard (d : ℕ) (hd : 1 ≤ d) : 4*(1+34*d)+2 ≤ 256*d := by omega

/-- Reciprocal coefficient-norm damping on the real interval below the crossover. -/
theorem reverse_crossover (t : ℝ) (d : ℕ) (ht : 0 ≤ t) (hh : t ≤ 1/2) :
    (2*t)^d ≤ 2*(1-t) := by
  have hh' : 2*t ≤ 1 := by linarith
  exact le_trans (pow_le_one₀ (by linarith) hh') (by linarith)

/-- The physically split forward/reciprocal positive arcs are compared before projection. -/
theorem folded_guard (t g f rb : ℝ) (ht : 0≤t) (hg : 0≤g)
    (hf : |f| ≤ g) (hb : |rb| ≤ 2*g) :
    t * f^2 + t * rb^2 ≤ 5*t*g^2 := by
  have h1 : f^2 ≤ g^2 := by simpa [sq_abs] using
    (sq_le_sq₀ (abs_nonneg f) hg).2 hf
  have h2 : rb^2 ≤ (2*g)^2 := by simpa [sq_abs] using
    (sq_le_sq₀ (abs_nonneg rb) (by linarith : 0 ≤ 2*g)).2 hb
  nlinarith [mul_le_mul_of_nonneg_left h1 ht, mul_le_mul_of_nonneg_left h2 ht]

/-- Necessary lower frequency from the exact cyclic notch; no continuum support claim. -/
theorem surviving_label (n d K : ℝ) (hd : K/256 < d+1) (hn : d+1 ≤ n) (hK : 0<K) :
    1/256 < n/K := by apply (lt_div_iff₀ hK).2; linarith

#print axioms conjugate_factor
#print axioms parameter_bounds
#print axioms forward_parameter
#print axioms cdf_floor
#print axioms degree_guard
#print axioms reverse_crossover
#print axioms folded_guard
#print axioms surviving_label
end D06WardComb145
