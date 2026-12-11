import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing

namespace D06R136ChargedGram

/-- Exact finite scalar telescoping for the sorted energy bins. -/
theorem geometric_exact (q a : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, a * q^k) * (1-q) = a*(1-q^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
    ring

/-- Geometric bin tail bound, not a count of spectral states. -/
theorem finite_geometric_tail (q a : ℝ) (hq : 0 ≤ q) (ha : 0 ≤ a) (n : ℕ) :
    (∑ k ∈ Finset.range n, a * q^k) * (1-q) ≤ a := by
  rw [geometric_exact]
  have hnon : 0 ≤ a * q^n := mul_nonneg ha (pow_nonneg hq _)
  nlinarith

/-- For a strict pair the monotone retained projections intersect at the
    smaller eigenvalue's cut. This is the exact ordered Gram subtraction. -/
theorem nested_cut_gram {R : Type*} [Ring R]
    (Oi Oj Q_i Q_j Pi_j : R) (hprod : Q_j * Q_i = Q_j)
    (hcomp : 1-Q_j = Pi_j) :
    Oj * Oi - Oj * Q_j * Q_i * Oi = Oj * Pi_j * Oi := by
  calc
    _ = Oj * (1 - Q_j*Q_i) * Oi := by noncomm_ring
    _ = _ := by rw [hprod, hcomp]

/-- The threshold multiplied by the bin-width factor bounds all retained
    intermediate eigenvalues, including a cutoff multiplier below one. -/
theorem retained_bin_price (x r m q H : ℝ) (hq : 0 < q)
    (hH : 0 ≤ H) (hi : q*r < x) (hm : m ≤ H*r) :
    m*q ≤ H*x := by
  calc
    m*q ≤ (H*r)*q := mul_le_mul_of_nonneg_right hm hq.le
    _ = H*(q*r) := by ring
    _ ≤ H*x := mul_le_mul_of_nonneg_left hi.le hH

/-- The charged-sector Gibbs factor can pay an external weight ratio
    and a cutoff below the entering energy. -/
theorem charged_budget (A B C : ℝ) :
    Real.exp (A+B) * Real.exp (-B-C) = Real.exp (A-C) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-- Actual fixed-cutoff pair weight comparison, in its exponential
    scalar inputs. Nonnegative sum terms permit this comparison before
    Bessel; finite checking does not supply the charged trace moment. -/
theorem pair_weight (p_i p_j R e : ℝ) (hR : p_i ≤ R*p_j) :
    p_i*e^2 ≤ R*p_j*e^2 := mul_le_mul_of_nonneg_right hR (sq_nonneg e)

/-- Thermal quartic HS sum uses this symmetric scalar AM-GM, then
    full charged Bessel. Its finite scalar proof is stated separately. -/
theorem quartic_weight_amgm (x y w : ℝ) (hw : 0 ≤ w) :
    x*y*w ≤ (x^2+y^2)/2*w := by
  apply mul_le_mul_of_nonneg_right _ hw
  nlinarith [sq_nonneg (x-y)]

/-- Input-oriented quarter-circle source and its symmetric physical
    normalization have the ratio exp(t*h). -/
theorem symmetric_propagated_price (t h H : ℝ) (ht : 0 ≤ t) (hh : h ≤ H) :
    Real.exp (t*h) ≤ Real.exp (t*H) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh ht)

/-- The exact quarter-clock exponent balance in the two S4 factors. -/
theorem quarter_exponents (N t : ℝ) (ht : N = 4*t) :
    N-2*t=2*t ∧ N/2-t=t := by
  constructor <;> linarith

#print axioms geometric_exact
#print axioms finite_geometric_tail
#print axioms nested_cut_gram
#print axioms retained_bin_price
#print axioms charged_budget
#print axioms pair_weight
#print axioms quartic_weight_amgm
#print axioms symmetric_propagated_price
#print axioms quarter_exponents

end D06R136ChargedGram
