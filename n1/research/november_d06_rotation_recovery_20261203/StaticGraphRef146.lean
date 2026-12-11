import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace D06StaticGraphRef146

/-- Dyadic accumulation of the otherwise non-orthogonal vertical outputs. -/
theorem dyadicSum {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    (∑ i ∈ s, g i)^2 ≤ (s.card : ℝ) * ∑ i ∈ s, (g i)^2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) g

/-- Each annulus exchanges a half power of the generator for its graph norm. -/
theorem bandGraph {ι : Type*} (s : Finset ι) (E m : ι → ℝ) (L : ℝ)
    (he : ∀ i ∈ s, L ≤ E i) (hp : ∀ i ∈ s, 0 ≤ E i)
    (hm : ∀ i ∈ s, 0 ≤ m i) :
    L * ∑ i ∈ s, E i * m i ≤ ∑ i ∈ s, (E i)^2 * m i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  calc
    L*(E i*m i) ≤ E i*(E i*m i) :=
      mul_le_mul_of_nonneg_right (he i hi) (mul_nonneg (hp i hi) (hm i hi))
    _ = E i^2*m i := by ring

/-- Positive resolvent smoothing for a full, possibly broadband input. -/
theorem resolventEnergy (e t : ℝ) : 4*t*e ≤ (e+t)^2 := by
  nlinarith [sq_nonneg (e-t)]

#print axioms dyadicSum
#print axioms bandGraph
#print axioms resolventEnergy
end D06StaticGraphRef146
