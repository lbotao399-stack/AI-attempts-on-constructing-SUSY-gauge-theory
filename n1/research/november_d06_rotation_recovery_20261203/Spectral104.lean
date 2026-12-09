import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic

/-! R104: finite algebra only, not analytic Wilson estimates or existence.
All hypotheses on thermal states, source mapping and the microscopic measure
are derived in the accompanying research note, not formalized here. -/

namespace WilsonD06.R104Spectral

/-- Ordinary thermal trace minus a parity supertrace. -/
theorem parity_mass (e o : ℝ) : ((e + o) - (e - o)) / 2 = o := by ring

theorem parity_ratio_bound {z e o δ : ℝ} (hz : 0 < z)
    (h : z = e + o) (hδ : z - (e - o) ≤ δ * z) :
    o / z ≤ δ / 2 := by
  apply (div_le_iff₀ hz).2
  linarith

/-- Summing a low-window row cost uses no eigenspace matching. -/
theorem restricted_row_cap {ι : Type*} (S : Finset ι)
    (w v : ι → ℝ) (k : ℝ) (hk : 0 ≤ k)
    (hs : ∀ i ∈ S, w i ≤ k * v i) {M : ℝ}
    (hv : ∑ i ∈ S, v i ≤ M) :
    ∑ i ∈ S, w i ≤ k * M := by
  calc
    ∑ i ∈ S, w i ≤ ∑ i ∈ S, k * v i := Finset.sum_le_sum hs
    _ = k * (∑ i ∈ S, v i) := by rw [Finset.mul_sum]
    _ ≤ k * M := mul_le_mul_of_nonneg_left hv hk

/-- One odd set of Wick slots cannot close into internal pairs. -/
theorem odd_slots_cross {a k c : ℕ} (h : 2*k+1 = 2*a+c) : 0 < c := by
  omega

/-- Masked Laplace weights dominate a sharp low window with polynomial price
if the positive multiplier is bounded below by c there. -/
theorem damped_window {ι : Type*} (S : Finset ι) (f w : ι → ℝ)
    {c E : ℝ} (hc : 0 < c) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hf : ∀ i ∈ S, c ≤ f i) (hE : ∑ i ∈ S, f i * w i ≤ E) :
    ∑ i ∈ S, w i ≤ E / c := by
  apply (le_div_iff₀ hc).2
  rw [mul_comm, Finset.mul_sum]
  exact (Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (hf i hi) (hw i hi))).trans hE

/-- Scalar expansion of the cross-jet cancellation in a single transfer basis. -/
theorem residual_square (u v p : ℝ) :
    p * (u-v)^2 = p*u^2 - p*(u*v) - p*(v*u) + p*v^2 := by ring

/-- If four connected mixed jets match up to ε, the squared difference
has at most the sum of the four errors. -/
theorem four_jet_bound {mm mg gm gg C ε : ℝ}
    (h₁ : mm ≤ C + ε) (h₂ : C - ε ≤ mg)
    (h₃ : C - ε ≤ gm) (h₄ : gg ≤ C + ε) :
    mm - mg - gm + gg ≤ 4*ε := by linarith

#print axioms parity_mass
#print axioms parity_ratio_bound
#print axioms restricted_row_cap
#print axioms odd_slots_cross
#print axioms damped_window
#print axioms residual_square
#print axioms four_jet_bound
end WilsonD06.R104Spectral
