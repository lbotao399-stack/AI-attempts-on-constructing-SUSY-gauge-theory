import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
open Finset
namespace D06ObservationHessian133

/-- The fixed-incidence row bound used on the actual nearest-neighbor
stencil; all off-diagonal contributions are retained. -/
theorem finiteRowCS {ι : Type*} [Fintype ι] (b : ι → ℝ) :
    (∑ i, b i)^2 ≤ (Fintype.card ι : ℝ) * ∑ i, (b i)^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) Finset.univ
    (fun _ : ι => (1 : ℝ)) b
  simpa [one_mul] using h

/-- Weighted Hilbert--Schmidt estimate in the A-eigenbasis. Symmetry of
the squared J entries, not commutation of J and A, is the hypothesis. -/
theorem symmetricFormTrace {ι : Type*} [Fintype ι]
    (b : ι → ℝ) (J : ι → ι → ℝ)
    (hs : ∀ i j, (J i j)^2 = (J j i)^2) :
    (∑ i, ∑ j, b i * b j * (J i j)^2) ≤
      ∑ i, ∑ j, (b i)^2 * (J i j)^2 := by
  have h1 : (∑ i, ∑ j, b i * b j * (J i j)^2) ≤
      ∑ i, ∑ j, ((b i)^2 + (b j)^2)/2 * (J i j)^2 := by
    apply sum_le_sum
    intro i hi
    apply sum_le_sum
    intro j hj
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    nlinarith [sq_nonneg (b i - b j)]
  have hc : (∑ i, ∑ j, (b j)^2 * (J i j)^2) =
      ∑ i, ∑ j, (b i)^2 * (J i j)^2 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    rw [hs j i]
  calc
    _ ≤ _ := h1
    _ = ((∑ i, ∑ j, (b i)^2 * (J i j)^2) +
           (∑ i, ∑ j, (b j)^2 * (J i j)^2))/2 := by
      rw [div_eq_mul_inv, ← sum_add_distrib, sum_mul]
      apply sum_congr rfl
      intro i hi
      rw [← sum_add_distrib, sum_mul]
      apply sum_congr rfl
      intro j hj
      ring
    _ = _ := by rw [hc]; ring

/-- For a one-layer shift, summing block pair upper bounds costs only
a single norm, independent of the number of blocks/layers. The chain
can be padded with a zero boundary layer to use this permutation. -/
theorem layerPairGuard {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (d : ι ≃ ι) (K : ℝ) (hK : 0 ≤ K) :
    (∑ i, K * a i * a (d i)) ≤ K * ∑ i, (a i)^2 := by
  have hx : ∑ i, (a (d i))^2 = ∑ i, (a i)^2 :=
    Equiv.sum_comp d (fun i => (a i)^2)
  have H : (∑ i, K * a i * a (d i)) ≤
      ∑ i, K * ((a i)^2 + (a (d i))^2)/2 := by
    apply sum_le_sum
    intro i hi
    have h := mul_nonneg hK (sq_nonneg (a i - a (d i)))
    nlinarith
  calc
    _ ≤ _ := H
    _ = K * ((∑ i, (a i)^2) + (∑ i, (a (d i))^2))/2 := by
      rw [div_eq_mul_inv, ← sum_add_distrib, mul_sum, sum_mul]
      apply sum_congr rfl
      intro i hi
      ring
    _ = _ := by rw [hx]; ring

/-- After conjugating the finite-range prior Hessian by the layer
weights, a lower diagonal field price still gives a coercive energy. -/
theorem conjugatedCoercivity (t k x e b : ℝ)
    (_hk : 0 ≤ k) (hx : 0 ≤ x)
    (ht : 20*k ≤ t) (he : |e| ≤ 3*k*x)
    (hb : 9*t*x/20-k*x ≤ b) : t*x/4 ≤ b+e := by
  have h1 := (abs_le.mp he).1
  have h2 := mul_le_mul_of_nonneg_right ht hx
  nlinarith

#print axioms finiteRowCS
#print axioms symmetricFormTrace
#print axioms layerPairGuard
#print axioms conjugatedCoercivity
end D06ObservationHessian133
