import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace AllOrderInferenceLimits

/-- If a shortest chain of k B-balls has adjacent center distances at most
2B+1, endpoint distances at most B, its total span is bounded as below. -/
theorem cover_chain_capacity (B k d : ℝ)
    (_hB : 0 ≤ B) (h : d ≤ 2*B + (k-1)*(2*B+1)) :
    d+1 ≤ k*(2*B+1) := by nlinarith

/-- The chain span gives the native-cover lower bound. -/
theorem cover_chain_lower (B k d : ℝ) (hB : 0 ≤ B)
    (h : d ≤ 2*B+(k-1)*(2*B+1)) :
    (d+1)/(2*B+1) ≤ k := by
  apply (div_le_iff₀ (by linarith : 0<2*B+1)).2
  exact cover_chain_capacity B k d hB h

/-- A longest-cut covariance exponent cannot compensate arbitrary cover
cost when its occurrence count is large. Pure nonnegative scalar step. -/
theorem parity_weight_lower (B m D k w ξ : ℝ)
    (hB : 0 ≤ B) (hw : 0 ≤ w)
    (hc : ((m-1)*D+1)/(2*B+1) ≤ k) :
    Real.exp ((w*(m-1)/(2*B+1)-ξ)*D)
      ≤ Real.exp (w*k - ξ*D) := by
  apply Real.exp_le_exp.mpr
  have hden : 0 < 2*B+1 := by linarith
  have hc' := mul_le_mul_of_nonneg_left hc hw
  have hpos : 0 ≤ w/(2*B+1) := div_nonneg hw hden.le
  have hid : w * (((m-1)*D+1)/(2*B+1)) =
      (w*(m-1)/(2*B+1))*D + w/(2*B+1) := by ring
  rw [hid] at hc'
  linarith

/-- Small marginal event mass bounds an expectation of a bounded
supported test, but does not bound its maximum. This is the pointwise
input to the elementary expectation bound. -/
theorem event_control (x p : ℝ) (_h0 : 0 ≤ x) (h1 : x ≤ 1)
    (hp : p = 0 ∨ p = 1) (hs : p = 0 → x = 0) : x ≤ p := by
  rcases hp with h|h
  · rw [hs h,h]
  · rwa [h]

/-- Parity tilt: covariance of proper disjoint marginals is exactly
the surviving full parity term, given the moment identities. -/
theorem parity_covariance (F G FG ε u v : ℝ)
    (h : FG = F*G + ε*u*v) : FG-F*G = ε*u*v := by
  rw [h]
  ring

/-- Any finite family whose coefficients all reach one at the same
configuration contributes at least one each in weighted sup sum. -/
theorem simultaneous_witness_sum {ι : Type*} (I : Finset ι) (a w : ι → ℝ)
    (ha : ∀ i ∈ I, 1 ≤ a i) (hw : ∀ i ∈ I, 1 ≤ w i) :
    (I.card : ℝ) ≤ ∑ i ∈ I, w i * a i := by
  calc
    _ = ∑ i ∈ I, (1 : ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum (fun i hi => by
      have h := mul_le_mul (hw i hi) (ha i hi) (by norm_num) (by linarith [hw i hi])
      simpa using h)

#print axioms cover_chain_capacity
#print axioms cover_chain_lower
#print axioms parity_weight_lower
#print axioms event_control
#print axioms parity_covariance
#print axioms simultaneous_witness_sum
end AllOrderInferenceLimits
