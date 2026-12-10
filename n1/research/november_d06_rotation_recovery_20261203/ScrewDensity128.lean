import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open scoped BigOperators
namespace D06ScrewDensity128

/-- One sheet in each x_i direction is stitched, not a volumetric tree charge in that direction. -/
theorem directionalTree (N : ℤ) :
    N*(N^2-1) + (N-1) = N^3-1 ∧ N^3-(N-1)=N^3-N+1 := by
  constructor <;> ring

/-- Positive union bound: no independence assumptions on the fields. -/
theorem unionBudget {ι : Type*} (S : Finset ι) (p : ι → ℚ) (u : ℚ)
    (h : ∀ i ∈ S, p i ≤ u) :
    (∑ i ∈ S, p i) ≤ S.card*u := by
  calc
    (∑ i ∈ S, p i) ≤ ∑ _i ∈ S, u := Finset.sum_le_sum h
    _ = S.card*u := by simp

/-- A few large spins cannot coexist with a small total. -/
theorem upperCount {ι : Type*} (S : Finset ι) (x : ι → ℚ) (t : ℚ)
    (h : ∀ i ∈ S, t ≤ x i) :
    S.card*t ≤ ∑ i ∈ S, x i := by
  calc
    S.card*t = ∑ _i ∈ S, t := by simp
    _ ≤ ∑ i ∈ S, x i := Finset.sum_le_sum h

/-- Actual angular moment outside the annulus is positive and costs at most the missing probability. -/
theorem angularTail {ι : Type*} (S : Finset ι) (p a : ι → ℚ) (m : ℕ)
    (hp : ∀ i ∈ S, 0≤p i) (ha : ∀ i ∈ S, 0≤a i) (hb : ∀ i ∈ S, a i ≤ 2) :
    0 ≤ (∑ i ∈ S, a i^m*p i) ∧ (∑ i ∈ S, a i^m*p i) ≤ 2^m*∑ i ∈ S, p i := by
  constructor
  · exact Finset.sum_nonneg (fun i hi => mul_nonneg (pow_nonneg (ha i hi) m) (hp i hi))
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i hi =>
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ha i hi) (hb i hi) m) (hp i hi))

/-- The log-volume price after dropping untested tree contractions. -/
theorem freeCost (βlog L M k cut : ℚ) :
    (L-k)*(3/2)*βlog - M*(3/2)*βlog + 3*k*cut =
      (L-M)*(3/2)*βlog + 3*k*(cut-βlog/2) := by ring

/-- Selecting sufficient free edges after excluding the N-1 connecting bonds. -/
theorem freeLow (x tree quota : ℚ) (hx : quota ≤ x) (ht : tree ≤ quota/2) :
    quota/2 ≤ x-tree := by linarith

#print axioms directionalTree
#print axioms unionBudget
#print axioms upperCount
#print axioms angularTail
#print axioms freeCost
#print axioms freeLow
end D06ScrewDensity128
