import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open scoped BigOperators
namespace D06R135SourceResponse

/-- Four nonempty leafless replica sets each contribute at least four
    edge incidences; the single union component has ≥16 incidences. -/
theorem fourReplicaIncidence (a b c d : ℕ) (ha : 4 ≤ a)
    (hb : 4 ≤ b) (hc : 4 ≤ c) (hd : 4 ≤ d) : 16 ≤ a+b+c+d := by omega

/-- An independent output direction appearing just once has zero
    integral even with arbitrary frozen other factors. -/
theorem singletonCancellation {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (c : ℝ) (hf : ∑ i, f i = 0) : ∑ i, c * f i = 0 := by
  rw [← Finset.mul_sum, hf, mul_zero]

/-- Exact algebra for the denominator-free posterior entropy price:
    A is E[R log R] and B=r log r, with the scalar convex bounds. -/
theorem posteriorEntropyPrice (A B r s : ℝ)
    (hA : A ≤ s-r) (hB : r-1 ≤ B) : A-B ≤ s-2*r+1 := by linarith

/-- If the centered likelihood RMS is small, its output density is
    bounded below (no global low-confidence division). -/
theorem outputDensityGood (r x : ℝ) (_hx : 0 ≤ x)
    (hx' : x ≤ 1/2) (hr : |r-1| ≤ x) : 1/2 ≤ r := by
  have h := (abs_le.mp hr).1
  linarith

/-- A deterministic numerator bound then places every actual source
    coordinate in the admitted profile cube. -/
theorem smallBranchGuard (r M x B κ β Δ : ℝ)
    (hr : 1/2 ≤ r) (hM : 0 ≤ M) (hx : 0 ≤ x)
    (_hβ : 0 < β) (hcap : 4*M*x ≤ 2*B*κ/β)
    (hΔ : |Δ| ≤ 2*M*x/r) : |Δ| ≤ 2*B*κ/β := by
  have hr0 : 0 < r := by linarith
  have h1 : (2*M*x/r) ≤ 4*M*x := by
    rw [div_le_iff₀ hr0]
    have hh : 0 ≤ (2*M*x)*(2*r-1) := by
      apply mul_nonneg
      · positivity
      · linarith
    nlinarith
  exact le_trans hΔ (le_trans h1 hcap)

/-- On a rare saturated branch, the fourth likelihood moment pays
    the full coarse entropy price without a small-r denominator. -/
theorem tailPayment (X c A : ℝ) (hc : 0 < c)
    (hX : c ≤ X) (hA : A ≤ X) : A ≤ X^2/c := by
  have hx : 0 ≤ X := le_trans (le_of_lt hc) hX
  calc
    A ≤ X := hA
    _ ≤ X^2/c := by
      rw [le_div_iff₀ hc]
      nlinarith [mul_nonneg hx (sub_nonneg.mpr hX)]

#print axioms fourReplicaIncidence
#print axioms singletonCancellation
#print axioms posteriorEntropyPrice
#print axioms outputDensityGood
#print axioms smallBranchGuard
#print axioms tailPayment
end D06R135SourceResponse
