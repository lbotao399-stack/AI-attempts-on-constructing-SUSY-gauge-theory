import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

namespace D06Measure126

-- Exact two-sign-pattern comparison of the six oriented physical staples.
theorem minority_dot (a b d : ℝ) (h : a+b+2*d ≤ a+b-2*d) : d ≤ 0 := by
  linarith

theorem six_split (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 5) :
    n^2 + (6-n)^2 ≤ 26 := by interval_cases n <;> decide

theorem outer_guard (a b d : ℝ) (h0 : d ≤ 0) (h1 : a+b ≤ 26) :
    a+b+2*d ≤ 26 := by linarith

theorem physical_rate :
    (61:ℝ)/20 < 4*(31/32:ℝ)*(6-Real.sqrt 26)*(7/8:ℝ) := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 26 by norm_num)
  have hn := Real.sqrt_nonneg (26:ℝ)
  have hu : Real.sqrt 26 < (51:ℝ)/10 := by
    by_contra! hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show (0:ℝ) ≤ Real.sqrt 26 + 51/10 by linarith)]
  linarith

-- Remez scaling identity, with denominator cross-multiplied.
theorem stereographic (a : ℝ) : (1-a)^2+4*a = (1+a)^2 := by ring

-- The conditional flag variance bound at good/bad conditional means.
theorem flag_bound (p q u v : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    p*q*(u-v)^2 ≤ 2*(q*(p*u^2)+p*(q*v^2)) := by
  have h := mul_nonneg (mul_nonneg hp hq) (sq_nonneg (u+v))
  nlinarith

theorem integrated_residual (eta v m bad error : ℝ) (he : 0 ≤ eta)
    (h : eta*(v-bad) ≤ m) (hb : bad ≤ error) :
    v-m ≤ (1-eta)*v + eta*error := by
  nlinarith [mul_le_mul_of_nonneg_left hb he]

-- Actual complex Auerbach coefficients are first bounded pointwise by magnitudes.
theorem envelope_normalization (d norm envelope : ℝ) (hd : 0 < d)
    (h : norm ≤ envelope) : norm ≤ d*(envelope/d) := by
  rw [mul_comm d, div_mul_cancel₀ envelope hd.ne']
  exact h

#print axioms minority_dot
#print axioms six_split
#print axioms outer_guard
#print axioms physical_rate
#print axioms stereographic
#print axioms flag_bound
#print axioms integrated_residual
#print axioms envelope_normalization

end D06Measure126
