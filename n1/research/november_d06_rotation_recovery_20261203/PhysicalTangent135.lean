import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace D06R135PhysicalTangent

/-- Native midpoint-to-site anticommutator bridge. AYA equations are the
    actual cut multiplier commuting k, followed by the J relative map. -/
theorem site_anticommutator {R : Type*} [Ring R]
    (A Y Ys a astar : R) (hL : A * Ys = Ys * a) (hR : Y * A = astar * Y) :
    A * (Ys * Y) + (Ys * Y) * A = Ys * (a + astar) * Y := by
  calc
    _ = (A * Ys) * Y + Ys * (Y * A) := by noncomm_ring
    _ = (Ys * a) * Y + Ys * (astar * Y) := by rw [hL, hR]
    _ = _ := by noncomm_ring

/-- Combine actual relative Q and coefficient Hessian. The H expression is
    the true second derivative of C, NOT a differential on the state. -/
theorem true_electric_combination {R : Type*} [Ring R] (a astar : R) :
    2 * (a*a + astar*astar) - (a*(a+astar)+(a+astar)*astar) =
      (a-astar)*(a-astar) - (a*astar-astar*a) := by
  noncomm_ring

/-- Relative skew connection and Hermitian metric-piece bracket. -/
theorem split_connection_bracket {R : Type*} [Ring R] (D S : R) :
    (D+S)*(-D+S) - (-D+S)*(D+S) = 2*(D*S-S*D) := by
  noncomm_ring

/-- Native charged spectral weight obtained from the difference metric
    relation on both internal legs; positive arithmetic mean is exact. -/
theorem charged_arithmetic_weight (x y t : ℝ) (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) :
    1 - ((x-t)/(x+t) + (y-t)/(y+t))/2 =
      ((2*t/(x+t)) + (2*t/(y+t)))/2 := by
  have hx0 : x + t ≠ 0 := by positivity
  have hy0 : y + t ≠ 0 := by positivity
  field_simp
  ring

/-- Replace arithmetic by geometric coefficient; no assertion of a
    positive matrix difference (only a scalar coefficient identity). -/
theorem gram_error (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u+v)/2 - Real.sqrt u * Real.sqrt v = (Real.sqrt u - Real.sqrt v)^2/2 := by
  nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv]

/-- Resolvent coordinate for the full internal interpolation when
    q=λ_j/λ_i=1+δ. The denominator is strictly positive on q>0. -/
theorem resolvent_ratio (x y t : ℝ) (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) :
    (2*t/(x+t)) / (1+(y/x-1)*(x/(x+t))) = 2*t/(y+t) := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hxt : x+t ≠ 0 := by positivity
  have hyt : y+t ≠ 0 := by positivity
  have hd : 1+(y/x-1)*(x/(x+t)) = (y+t)/(x+t) := by
    field_simp
    ring
  rw [hd]
  field_simp

/-- Product commutator used to control the charged resolvent polynomials;
    the actual analytic domain and uniform operator bounds are separate. -/
theorem commutator_product {R : Type*} [Ring R] (D U V : R) :
    D*(U*V)-(U*V)*D = (D*U-U*D)*V + U*(D*V-V*D) := by
  noncomm_ring

/-- The exact low-band price after the actual local error divided by h²
    has a volume-uniform thermal squared sum. -/
theorem charged_gram_band_price (K h H W : ℝ) (h0 : 0 ≤ h) (hH : h ≤ H)
    (_hK : 0 ≤ K) (hK1 : K ≤ 1) (hW : K*h^2 ≤ W^2) :
    K*h^5 ≤ H^5 ∧ K*h^5 ≤ W^2*H^3 := by
  have hh3 : h^3 ≤ H^3 := pow_le_pow_left₀ h0 hH 3
  have hh5 : h^5 ≤ H^5 := pow_le_pow_left₀ h0 hH 5
  constructor
  · calc
      K*h^5 ≤ 1*h^5 := mul_le_mul_of_nonneg_right hK1 (pow_nonneg h0 _)
      _ ≤ H^5 := by simpa using hh5
  · calc
      K*h^5 = (K*h^2)*h^3 := by ring
      _ ≤ W^2*h^3 := mul_le_mul_of_nonneg_right hW (pow_nonneg h0 _)
      _ ≤ W^2*H^3 := mul_le_mul_of_nonneg_left hh3 (sq_nonneg W)


/-- True midpoint cut: the coefficient-only second angular derivative is
    the double commutator. Its mandated prefactor produces this complete
    double anticommutator (the sandwich has coefficient +2). -/
theorem midpoint_electric_double {R : Type*} [Ring R] (P X : R) :
    2*(P*P*X + X*P*P) - (P*(P*X-X*P) - (P*X-X*P)*P) =
      P*(P*X+X*P) + (P*X+X*P)*P := by
  noncomm_ring

/-- Ordered full intermediate weight of the two-placement vector Gram,
    at finite external eigenvalues. The first c term is the actual
    half-cell multiplier that can be paid by the true cut f-sum. -/
theorem two_placement_weight (x y t : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (x+y+2*t)/(2*Real.sqrt (x*y)) =
      (x+y)/(2*Real.sqrt (x*y)) + t/(Real.sqrt (x*y)) := by
  have h0 : Real.sqrt (x*y) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (mul_pos hx hy))
  field_simp

/-- The difference between the geometric charged-resolvent Gram and
    split two-placement vectors vanishes at equal positive external energies. -/
theorem gram_tie_weight (x t : ℝ) (hx : 0 < x) (ht : 0 < t) :
    Real.sqrt ((x+t)/(2*x))*Real.sqrt ((x+t)/(2*x)) =
      (1+t/x)/2 := by
  have h0 : 0 ≤ (x+t)/(2*x) := by positivity
  rw [← pow_two, Real.sq_sqrt h0]
  field_simp

#print axioms site_anticommutator
#print axioms true_electric_combination
#print axioms split_connection_bracket
#print axioms charged_arithmetic_weight
#print axioms gram_error
#print axioms resolvent_ratio
#print axioms commutator_product
#print axioms charged_gram_band_price
#print axioms midpoint_electric_double
#print axioms two_placement_weight
#print axioms gram_tie_weight
end D06R135PhysicalTangent
