import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! R112 finite positive weighted Fourier mass arithmetic. The actual exterior
Ward and transfer suppliers, and Fejer Fourier identity, are analytic inputs. -/
open scoped BigOperators
namespace D06R112Diag

theorem positive_soft_mass {ι : Type*} [DecidableEq ι]
    (s u : Finset ι) (K F : ι → ℝ) (c : ℝ)
    (hsub : s ⊆ u) (hF : ∀ i ∈ u, 0 ≤ F i)
    (hK : ∀ i ∈ u, 0 ≤ K i) (hc : ∀ i ∈ s, c ≤ K i) :
    c * (∑ i ∈ s, F i) ≤ ∑ i ∈ u, K i * F i := by
  rw [Finset.mul_sum]
  calc
    (∑ i ∈ s, c * F i) ≤ ∑ i ∈ s, K i * F i :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hc i hi) (hF i (hsub hi))
    _ ≤ ∑ i ∈ u, K i * F i := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun i hi _ => mul_nonneg (hK i hi) (hF i hi))

theorem weighted_covariance {ι : Type*} (s : Finset ι)
    (a C G : ι → ℝ) (A err : ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hA : ∀ i ∈ s, a i ≤ A)
    (hG : ∀ i ∈ s, 0 ≤ G i)
    (hC : ∀ i ∈ s, C i ≤ G i + err)
    (hn : ∑ i ∈ s, a i = 1) :
    (∑ i ∈ s, a i * C i) ≤ A * (∑ i ∈ s, G i) + err := by
  calc
    (∑ i ∈ s, a i * C i) ≤ ∑ i ∈ s, a i * (G i + err) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hC i hi) (ha i hi)
    _ = (∑ i ∈ s, a i * G i) + (∑ i ∈ s, a i) * err := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ A * (∑ i ∈ s, G i) + err := by
      rw [hn, one_mul, Finset.mul_sum]
      exact add_le_add (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hA i hi) (hG i hi)) (le_refl err)

theorem hard_plane_subset {ι : Type*} (s : Finset ι)
    (F G : ι → ℝ) (C M : ℝ) (h : ∀ i ∈ s, F i ≤ C * G i + M) :
    (∑ i ∈ s, F i) ≤ C * (∑ i ∈ s, G i) + (s.card : ℝ) * M := by
  calc
    (∑ i ∈ s, F i) ≤ ∑ i ∈ s, (C * G i + M) := Finset.sum_le_sum h
    _ = C * (∑ i ∈ s, G i) + (s.card : ℝ) * M := by
      simp [Finset.sum_add_distrib, Finset.mul_sum]

theorem hard_gain_scaling (W gain poly : ℝ) :
    W^2 * (gain + W^3 * poly) = W^2 * gain + W^5 * poly := by ring

#print axioms positive_soft_mass
#print axioms weighted_covariance
#print axioms hard_plane_subset
#print axioms hard_gain_scaling
end D06R112Diag
