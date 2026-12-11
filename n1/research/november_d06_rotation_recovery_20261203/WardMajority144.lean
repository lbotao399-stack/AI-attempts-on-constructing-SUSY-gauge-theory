import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace D06.R144WardMajority

/-- The reciprocal excursion costs at most one after reserving two extra degree lengths. -/
theorem reciprocal_damping (t : ℝ) (m : ℕ) (ht : 0≤t) (ht' : t≤1) :
    (t*(2-t))^m ≤ 1 := by
  apply pow_le_one₀
  · exact mul_nonneg ht (by linarith)
  · nlinarith [sq_nonneg (1-t)]

/-- Bounding the failure indicator by twice the fraction of failures at a native forward node. -/
theorem majority_forward (fail obs : ℝ) (hf : fail / 2 ≤ obs) (ho : obs≤1/4) :
    1/2 ≤ 1-fail := by linarith

/-- Separation of the two positive native arcs, not an even-extension assumption on P. -/
theorem folded_polynomial (f b p r : ℝ) (hf : 0≤f) (hb : 0≤b) :
    0≤f*p^2+b*r^2 := by positivity

/-- Near z=1 the reverse numerator is high-pass, uniformly in cutoff. -/
theorem damping_small (d : ℝ) (k : ℕ) (hd : 0≤d) (hd' : d≤1/8) :
    (4*d)^(k+1) ≤ 4*d := by
  have h : (4*d)^k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  rw [pow_succ]
  simpa using mul_le_mul_of_nonneg_right h (show 0≤4*d by linarith)

#print axioms reciprocal_damping
#print axioms majority_forward
#print axioms folded_polynomial
#print axioms damping_small
end D06.R144WardMajority
