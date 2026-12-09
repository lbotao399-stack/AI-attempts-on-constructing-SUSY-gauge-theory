import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Finite kernel and radius bookkeeping for conditional marked rough flags.
The path-kernel identification/Berezin input is mathematical, not axiomatized here. -/
namespace D06.ConditionalBridge108
open scoped BigOperators

theorem finiteMarkov {ι : Type*} (s : Finset ι) (w d : ι → ℝ) (b : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hd : ∀ i ∈ s, b ≤ d i) :
    b * ∑ i ∈ s, w i ≤ ∑ i ∈ s, w i * d i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  simpa [mul_comm] using mul_le_mul_of_nonneg_left (hd i hi) (hw i hi)

theorem sourceBall (p v d : ℝ) (hp : 7/8 ≤ p) (hv : v ≤ 9/8)
    (hd : d ≤ 1/16) (hv0 : 0 ≤ v) :
    (v-1 + v*d)/p ≤ 25/112 := by
  apply (div_le_iff₀ (by linarith : 0 < p)).2
  nlinarith [mul_nonneg hv0 (sub_nonneg.mpr hd)]

theorem logBudget (p v d : ℝ) (hp : 7/8 ≤ p) (hv : v ≤ 9/8)
    (hd : 0 ≤ d) : 4/3*(v*d/p) ≤ 2*d := by
  have hp0 : 0 < p := by linarith
  have h : v*d/p ≤ 3/2*d := by
    apply (div_le_iff₀ hp0).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hv) hd, mul_nonneg (sub_nonneg.mpr hp) hd]
  linarith

theorem sectorMass (m bad L ξ : ℝ) (hL : L ≤ m) (hξ : ξ ≤ L/8)
    (hb : bad ≤ ξ) : 7/8*m ≤ m-bad := by linarith

theorem sectorRadius (m z B e : ℝ) (hz : 7/8*m ≤ z) (hz0 : 0 < z)
    (hB : B ≤ e*m) (he : 0 ≤ e) : B/z ≤ 8/7*e := by
  apply (div_le_iff₀ hz0).2
  nlinarith [mul_nonneg (sub_nonneg.mpr hz) he]

#print axioms finiteMarkov
#print axioms sourceBall
#print axioms logBudget
#print axioms sectorMass
#print axioms sectorRadius
end D06.ConditionalBridge108
