import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open scoped BigOperators
namespace D06TransverseReview127

/-- Almost positive discrete characteristic: repair with mass eps at the origin. -/
theorem repairedWindow {ι : Type*} (S : Finset ι) (c φ a : ι → ℚ) (ε : ℚ)
    (hc : ∀ j ∈ S, 0≤c j) (ha : ∀ j ∈ S, 0≤ a j) (hφ : ∀ j ∈ S, -ε ≤ φ j) :
    -(ε * (∑ j ∈ S, c j * a j)) ≤ ∑ j ∈ S, c j * φ j * a j := by
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum; intro i hi
  have hz : 0 ≤ φ i + ε := by linarith only [hφ i hi]
  nlinarith only [mul_nonneg (mul_nonneg (hc i hi) (ha i hi)) hz]
/-- Reshuffle sums first: a fixed Hilbert state gets one full Fourier frame budget,
    not that budget for each source momentum. -/
theorem frameBudget {ι κ : Type*} (I : Finset ι) (K : Finset κ)
    (p : ι → ℚ) (a : κ → ι → ℚ) (h : ℚ) (hp : ∀ x ∈ I, 0≤p x)
    (hf : ∀ x ∈ I, ∑ k ∈ K, a k x ≤ h) :
    ∑ k ∈ K, ∑ x ∈ I, p x*a k x ≤ (∑ x ∈ I, p x)*h := by
  rw [Finset.sum_comm, Finset.sum_mul]; apply Finset.sum_le_sum; intro x hx
  rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hf x hx) (hp x hx)
theorem parsevalPrice (N K ε : ℚ) (hN : 0 < N)
    (h : K*N^2 ≤ N^3*ε) : K ≤ N*ε := by
  by_contra! hh
  nlinarith only [mul_pos (sub_pos.mpr hh) (sq_pos_of_pos hN), h]
/-- An explicit signed-permutation witness for a pair of odd index differences;
    k1+k2=−2p, k3=−2t. This is about orbit labels, not a spectral assertion. -/
theorem twoOddWitness (k1 k2 k3 p t : ℤ) (h12 : 2*p = -k1-k2)
    (h3 : 2*t = -k3) :
    (p+k1)-p=k1 ∧ (-p)-(p+k1)=k2 ∧ (-t)-t=k3 := by omega

#print axioms repairedWindow
#print axioms frameBudget
#print axioms parsevalPrice
#print axioms twoOddWitness
end D06TransverseReview127
