import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! R107 controlled part: finite bathtub/reweighting and exponents. Neither
the continuous Haar law nor its boundary-layer asymptotic is postulated here. -/
namespace D06.NoiseLower107
open Finset

/-- Finite equal-volume rearrangement: the weighted mass of a superlevel
selection dominates that of any equally large alternative whose selections
satisfy the indicated pointwise sign condition. -/
theorem finiteBathtub {ι : Type*} (S : Finset ι) (a b w : ι → ℝ) (t : ℝ)
    (hm : ∑ i ∈ S, a i = ∑ i ∈ S, b i)
    (hs : ∀ i ∈ S, (a i-b i)*(w i-t) ≤ 0) :
    ∑ i ∈ S, a i*w i ≤ ∑ i ∈ S, b i*w i := by
  have h := Finset.sum_nonpos hs
  have e : ∀ i, (a i-b i)*(w i-t) =
                  (a i*w i-b i*w i) - (a i*t-b i*t) := by intro; ring
  simp_rw [e] at h
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, hm, sub_self, sub_zero] at h
  linarith

/-- If inside-shell conditional reweight exceeds the outside reweight,
the normalized outside mass cannot increase. Zero masses are allowed
because this is stated in cross-multiplied form. -/
theorem radialTailMonotone (I O u v : ℝ) (hI : 0 ≤ I) (hO : 0 ≤ O)
    (h : v ≤ u) : O*v*(I+O) ≤ O*(I*u+O*v) := by
  nlinarith [mul_nonneg (mul_nonneg hO hI) (sub_nonneg.mpr h)]

/-- Fixed-radius asymptotic exponential on the actual K_cal=1 calendar. -/
theorem fixedRadiusPower (δ γ : ℝ) (h : δ^2/2 < γ) :
     0 < 4*γ - 2*δ^2 := by linarith

/-- Trigonometric half-angle squared factors for the S³ Haar Jacobian
after r=2 sin(θ/2); the remaining square-root Jacobian is a written calculation. -/
theorem radialNumerator (s c : ℝ) (h : s^2+c^2=1) :
    (2*s*c)^2 = (2*s)^2*(1-(2*s)^2/4) := by nlinarith [congrArg (fun x : ℝ => x * (4*s^2)) h]

#print axioms finiteBathtub
#print axioms radialTailMonotone
#print axioms fixedRadiusPower
#print axioms radialNumerator
end D06.NoiseLower107
