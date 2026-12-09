import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! R103 finite algebra only, for the exact three-bin signed kernel and
the multiplicative denominator envelope of the clustered-pole bump.
No transfer, Gibbs, or continuum estimate is formalized here. -/
namespace D06FockBandpass103

/-- Triple-angle polynomial factorization: two vanished low moments.
In the original two-arc clock, 5H(u,p)-8H(2u,p)+3H(3u,p) excludes
static and equal-slice terms. This kernel is O((a n)^4) at torus time
distance n when u=O(a), so the R103 analytic short-range crossing
estimate costs O(a^4 β^10). No retained gauge term is estimated here. -/
theorem timeKernel (c : ℝ) :
    5*c - 8*(2*c^2-1) + 3*(4*c^3-3*c) =
      4*(c-1)^2*(3*c+2) := by ring

/-- Exact z-coordinates of the second and third clock bins are
ζ₂=4-x and ζ₃=(3-x)². This identity keeps the finite-bin correction. -/
theorem integerBandIdentity (x t : ℝ) (ht : 0 < t)
    (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    5*t/(t+1) - 8*t/(t+4-x) + 3*t/(t+(3-x)^2) =
    t*((10*x-3*x^2)*t + (120-120*x+42*x^2-5*x^3)) /
       ((t+1)*(t+4-x)*(t+(3-x)^2)) := by
  have h1 : 0 < t+1 := by linarith
  have h2 : 0 < t+4-x := by linarith
  have h3 : 0 < t+(3-x)^2 := by positivity
  field_simp [ne_of_gt h1, ne_of_gt h2, ne_of_gt h3]
  ring

/-- The actual finite-bin correction has the right sign at small frequency. -/
theorem integerBandPositive (x t : ℝ) (ht : 0 < t)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 < 5*t/(t+1) - 8*t/(t+4-x) + 3*t/(t+(3-x)^2) := by
  rw [integerBandIdentity x t ht hx0 hx1]
  have hA : 0 ≤ 10*x-3*x^2 := by
    nlinarith [mul_nonneg hx0 (show 0 ≤ 10-3*x by linarith)]
  have hB : 0 < 120-120*x+42*x^2-5*x^3 := by
    have hsq : 0 ≤ x^2 := sq_nonneg x
    have h0 : 0 ≤ 120*(1-x) := mul_nonneg (by norm_num) (by linarith)
    have h1 : 0 ≤ x^2*(42-5*x) := mul_nonneg hsq (by linarith)
    by_cases hz : x = 0
    · subst x; norm_num
    · have hp : 0 < x^2 := by positivity
      have hpp := mul_pos hp (show 0 < 42-5*x by linarith)
      nlinarith
  have hC : 0 < (10*x-3*x^2)*t + (120-120*x+42*x^2-5*x^3) :=
    add_pos_of_nonneg_of_pos (mul_nonneg hA ht.le) hB
  have h1 : 0 < t+1 := by linarith
  have h2 : 0 < t+4-x := by linarith
  have h3 : 0 < t+(3-x)^2 := by positivity
  exact div_pos (mul_pos ht hC) (mul_pos (mul_pos h1 h2) h3)

/-- One clustered pole divided by the repeated central denominator lies
between 1 and its offset ζ whenever t≥0 and ζ≥1. -/
theorem poleRatio (z t : ℝ) (ht : 0 ≤ t) (hz : 1 ≤ z) :
    1 ≤ (t+z)/(t+1) ∧ (t+z)/(t+1) ≤ z := by
  have hp : 0 < t+1 := by linarith
  constructor
  · apply (le_div_iff₀ hp).2; linarith
  · apply (div_le_iff₀ hp).2
    nlinarith [mul_nonneg ht (sub_nonneg.mpr hz)]

/-- Finite denominator envelope, no assumption of independence or a
particular set of approximate equally spaced nodes. -/
theorem clusteredDenominator {I : Type*} (S : Finset I) (z : I → ℝ)
    (t : ℝ) (ht : 0 ≤ t) (hz : ∀ i ∈ S, 1 ≤ z i) :
    1 ≤ ∏ i ∈ S, (t+z i)/(t+1) ∧
    (∏ i ∈ S, (t+z i)/(t+1)) ≤ ∏ i ∈ S, z i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hza := hz a (Finset.mem_insert_self a S)
    have hzs := ih (fun i hi => hz i (Finset.mem_insert_of_mem hi))
    have hpa := poleRatio _ _ ht hza
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    constructor
    · calc
        1 = 1*1 := by norm_num
        _ ≤ _ := mul_le_mul hpa.1 hzs.1 (by norm_num) (by linarith [hpa.1])
    · apply mul_le_mul hpa.2 hzs.2 (by linarith [hzs.1]) (by linarith [hza])

end D06FockBandpass103

#print axioms D06FockBandpass103.timeKernel
#print axioms D06FockBandpass103.integerBandIdentity
#print axioms D06FockBandpass103.integerBandPositive
#print axioms D06FockBandpass103.poleRatio
#print axioms D06FockBandpass103.clusteredDenominator
