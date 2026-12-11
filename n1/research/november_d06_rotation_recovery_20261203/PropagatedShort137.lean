import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace D06ShortArc137

/-- Real quaternion coordinates with generators i sigma_a/2: the added
uncolored derivative ratio is the negative Casimir, not a positive
pathwise weight. -/
theorem middle_casimir (b c x y z : ℝ) (hu : c^2+x^2+y^2+z^2=1) :
    -((b*(-c/4)+b^2*(-x/2)^2)+(b*(-c/4)+b^2*(-y/2)^2)+
       (b*(-c/4)+b^2*(-z/2)^2)) =
    (3*b*c-b^2*(1-c^2))/4 := by
  nlinarith only [congrArg (fun v : ℝ => b^2*v) hu]

theorem center_mark_envelope (b c : ℝ) (hb : 0 ≤ b)
    (hl : -1 ≤ c) (hr : c ≤ 1) :
    |3*b*c-b^2*(1-c^2)| ≤ 3*b+b^2 := by
  have hmc : 0 ≤ 1 - c := by linarith
  have hpc : 0 ≤ 1 + c := by linarith
  have hc : c^2 ≤ 1 := by nlinarith only [mul_nonneg hmc hpc]
  have hbc : b*c ≤ b := by nlinarith [mul_nonneg hb (by linarith : 0≤1-c)]
  have hbcn : -b ≤ b*c := by nlinarith [mul_nonneg hb (by linarith : 0≤1+c)]
  have hm : 0 ≤ b^2*(1-c^2) := mul_nonneg (sq_nonneg b) (by linarith)
  have hM : b^2*(1-c^2) ≤ b^2 := by nlinarith [sq_nonneg (b*c)]
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg b]

/-- Exact reweighting for a physical pair with N=r+2t:
the orientation price is (x/y)^t, not (x/y)^(N/2). -/
theorem oriented_arcs (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) (r t : ℕ) :
    x^(r+2*t) / ((x*y)^t) = x^r*(x/y)^t := by
  rw [two_mul, pow_add, pow_add, mul_pow, div_pow]
  field_simp [hx,hy]

/-- The exponential R74 floor beats any prescribed beta-linear price
only after the microscopic endpoint cost has also been accounted for. -/
theorem short_clock_cost (k c b a : ℝ) (hb : 0 ≤ b) (h : a+4 ≤ c*k) :
    Real.exp (-c*k*b+4*b) ≤ Real.exp (-a*b) := by
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) hb]

/-- Concrete squared triangle that bounds the raw midpoint derivative
by the uncolored sum of local positive Casimirs. -/
theorem two_link_graph (x y : ℝ) : (x+y)^2 ≤ 2*(x^2+y^2) := by
  nlinarith [sq_nonneg (x-y)]

#print axioms middle_casimir
#print axioms center_mark_envelope
#print axioms oriented_arcs
#print axioms short_clock_cost
#print axioms two_link_graph
end D06ShortArc137
