import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! R103 finite algebra. Conditional expectation self-adjointness/exterior locality
    are explicit inputs, not formalized Gibbs theorems. No physical bound claimed. -/
namespace D06R103ExteriorForce

/-- The two (generally different, not assumed commuting) exterior projections
preserve the far two-point bilinear form. Here the two retention assumptions
follow from the complete mark and collar support, respectively. -/
theorem disjointExterior {V S : Type*} (k : V → V → S) (P Q : V → V)
    (p : ∀ x y, k (P x) y = k x (P y)) (q : ∀ x y, k x (Q y) = k (Q x) y)
    (x y : V) (ext₁ : P y = y) (ext₂ : Q (P x) = P x) :
    k x y = k (P x) (Q y) := by
  calc
    k x y = k (P x) y := by rw [p,ext₁]
    _ = k (P x) (Q y) := by rw [q,ext₂]

/-- A tested finite-range even contact polynomial, or its Taylor jet, vanishes
at a filter with all the required normalized power sums zero. -/
theorem annihilateJets {R I J : Type*} [CommRing R]
    (s : Finset I) (t : Finset J) (c : I → R) (z : I → R)
    (coeff : J → R) (deg : J → ℕ)
    (hm : ∀ j ∈ t, ∑ i ∈ s, c i * z i ^ deg j = 0) :
    ∑ i ∈ s, c i * ∑ j ∈ t, coeff j * z i ^ deg j = 0 := by
  calc
    _ = ∑ i ∈ s, ∑ j ∈ t, coeff j * (c i * z i ^ deg j) := by
      apply Finset.sum_congr rfl; intro i hi
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j hj; ring
    _ = ∑ j ∈ t, ∑ i ∈ s, coeff j * (c i * z i ^ deg j) := Finset.sum_comm
    _ = 0 := by
      apply Finset.sum_eq_zero; intro j hj
      rw [← Finset.mul_sum, hm j hj, mul_zero]
end D06R103ExteriorForce
