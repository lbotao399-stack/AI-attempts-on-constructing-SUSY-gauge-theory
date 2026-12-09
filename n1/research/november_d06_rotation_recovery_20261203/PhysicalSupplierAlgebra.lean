import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Finite algebra and scalar price checks for R102's exact EOM,
physical-frequency Stieltjes and conditional reflection suppliers.
These do not formalize the signed transfer/RP hypotheses or continuum limit. -/
namespace D06R102Supplier
open Finset

/-- The squared finite-time ratio is nonnegative and its soft contribution
is bounded by the spectral numerator divided by the nonzero clock frequency. -/
theorem stieltjesSoft (s d : ℝ) (hs : 0 ≤ s) (hd : 0 < d) :
    0 ≤ s / (s+d) ∧ s / (s+d) ≤ 1 ∧ s/(s+d) ≤ s/d := by
  have htot : 0 < s+d := by positivity
  refine ⟨div_nonneg hs htot.le, (div_le_iff₀ htot).2 (by linarith), ?_⟩
  apply (div_le_div_iff₀ htot hd).2
  nlinarith

/-- With r=e^-h, the folded clock denominator separates into the
zero-frequency gap squared and the frequency part. -/
theorem clockDenominator (r c : ℝ) :
    1-2*r*c+r^2 = (1-r)^2 + 2*r*(1-c) := by ring

theorem ratioNormalize (r d : ℝ) (hr : r ≠ 0)
    (hden : (1-r)^2+r*d ≠ 0) :
    ((1-r)^2/r) / ((1-r)^2/r+d) = (1-r)^2/((1-r)^2+r*d) := by
  field_simp

/-- Exact angular contact payment for the full hopping trace.
The scalar EOM is supplied externally by an undivided Berezin change. -/
theorem eomShell {ι : Type*} (S : Finset ι) (bond : ι → ℝ) (A q c ψ : ℝ)
    (h : (∑ j ∈ S, bond j) = 2*(A*q-6)) :
    c * (∑ j ∈ S, ψ*bond j/4) = c*ψ*(A*q-6)/2 := by
  calc
    _ = c*(∑ j ∈ S, (ψ/4)*bond j) := by
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [← Finset.mul_sum,h]; ring

theorem eomDouble (A C Q M : ℝ) :
    A*(A*C+Q)+M=A^2*C+A*Q+M := by ring

/-- Conditional-projection norm inequality in the exact RP-Cauchy case. -/
theorem conditionalProjection (v G : ℝ) (hv : 0 ≤ v) (h : v*v ≤ G*v) : v ≤ G ∨ v=0 := by
  by_cases hz : v=0
  · exact Or.inr hz
  · left
    by_contra! hgt
    have hp : 0 < v := lt_of_le_of_ne hv (Ne.symm hz)
    exact (not_lt_of_ge h) (mul_lt_mul_of_pos_right hgt hp)

/-- Robust perturbation closure. Inputs e,d majorize the **actual** errors;
this inequality alone supplies no stochastic estimate. -/
theorem conditionalProjectionError (v G e d : ℝ)
    (_hv : 0 ≤ v) (hG : 0 ≤ G) (he : 0 ≤ e) (hd : 0 ≤ d)
    (h : v*v ≤ (G+e)*v+d^2) : v ≤ G+e+d := by
  by_contra! hn
  have h1 : 0 < v-d := by linarith
  have h2 : d < v-(G+e) := by linarith
  have h3 : d ≤ v := by linarith
  have h4 : d*d < v*(v-(G+e)) := by
    have hvp : 0 < v := by linarith
    calc
      d*d ≤ v*d := mul_le_mul_of_nonneg_right h3 hd
      _ < v*(v-(G+e)) := mul_lt_mul_of_pos_left h2 hvp
  nlinarith

/-- True signed weights with static bound B and ratio s/d: a finite sum
can be bounded after static positivity, preserving the physical denominator. -/
theorem finiteSoftPrice {ι : Type*} (T : Finset ι) (w d s B : ι → ℝ) (g : ℝ)
    (hw : ∀ j ∈ T, 0 ≤ w j) (hd : ∀ j ∈ T, 0 < d j)
    (hs : ∀ j ∈ T, 0 ≤ s j) (hB : ∀ j ∈ T, 0 ≤ B j)
    (hg : ∀ j ∈ T, s j ≤ g^2) :
    ∑ j ∈ T, w j * B j * (s j/(s j+d j)) ≤
      g^2*(∑ j ∈ T, w j*B j/d j) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have h1 := (stieltjesSoft (s j) (d j) (hs j hj) (hd j hj)).2.2
  have h2 := div_le_div_of_nonneg_right (hg j hj) (hd j hj).le
  calc
    _ ≤ w j*B j*(g^2/d j) := mul_le_mul_of_nonneg_left (le_trans h1 h2) (mul_nonneg (hw j hj) (hB j hj))
    _ = _ := by ring

/-- Fixed physical frequency normalization and combined soft-sector counting
on the stated joint calendar. Rational power bookkeeping only. -/
theorem softCombinedExponent (δ ε : ℚ) :
    -4 + 2*(1+δ) + 3 - 3*(1-ε) = -2+2*δ+3*ε := by ring

theorem compensatedClockExponent (j : ℚ) : 1 + 2*j = 2*j+1 := by ring

#print axioms stieltjesSoft
#print axioms clockDenominator
#print axioms ratioNormalize
#print axioms eomShell
#print axioms eomDouble
#print axioms conditionalProjection
#print axioms conditionalProjectionError
#print axioms finiteSoftPrice
#print axioms softCombinedExponent
#print axioms compensatedClockExponent
end D06R102Supplier
