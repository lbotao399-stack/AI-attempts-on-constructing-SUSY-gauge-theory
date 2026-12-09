import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite parts of the full Casimir/retained-channel Ward, cross covariance,
and patching inequalities. Does not formalize disintegration or Wilson bounds. -/
namespace D06.ForceCompensation110
open scoped BigOperators

theorem jointCasimir {ι : Type*} (s : Finset ι) (b β : ℝ)
    (cur jac jet gauge logK : ι → ℝ)
    (cas : ∑ i ∈ s, jac i = -(2*b)) :
    2*b = -(∑ i ∈ s, (jac i - jet i +
      cur i * (-β*gauge i-cur i+logK i))) -
      (∑ i ∈ s, (β*cur i*gauge i+cur i^2+jet i)) +
      (∑ i ∈ s, cur i*logK i) := by
  have h : (∑ i ∈ s, (jac i - jet i + cur i * (-β*gauge i-cur i+logK i))) +
      (∑ i ∈ s, (β*cur i*gauge i+cur i^2+jet i)) -
      (∑ i ∈ s, cur i*logK i) = ∑ i ∈ s, jac i := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (by intros; ring)
  linarith

theorem kernelCentered {ι : Type*} (s : Finset ι) (p v : ι → ℝ)
    (hp : ∑ i ∈ s, p i = 1) (mean c : ℝ)
    (hm : ∑ i ∈ s, p i*v i = mean) :
    ∑ i ∈ s, p i*(c*(v i-mean)) = 0 := by
  calc
    _ = c*((∑ i ∈ s, p i*v i)-(∑ i ∈ s, p i)*mean) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl (by intros; ring)
    _ = 0 := by rw [hp, hm]; ring

theorem shieldedPair {ι : Type*} (s : Finset ι)
    (w f g p q : ι → ℝ)
    (left : ∑ i ∈ s, w i*((f i-p i)*g i) = 0)
    (right : ∑ i ∈ s, w i*(p i*(g i-q i)) = 0) :
    (∑ i ∈ s, w i*(f i*g i)) = ∑ i ∈ s, w i*(p i*q i) := by
  calc
    _ = (∑ i ∈ s, w i*(p i*q i)) + (∑ i ∈ s, w i*((f i-p i)*g i)) +
          (∑ i ∈ s, w i*(p i*(g i-q i))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (by intros; ring)
    _ = _ := by rw [left, right]; ring

theorem patchedQuadratic {ι : Type*} (s : Finset ι) (u : ι → ℝ) (M cost : ℝ)
    (H : ∑ i ∈ s, (u i)^2 ≤ M*cost) :
    (∑ i ∈ s, u i)^2 ≤ (s.card:ℝ)*(M*cost) :=
by
  have h : (∑ i ∈ s, u i)^2 ≤ (s.card:ℝ)*(∑ i ∈ s, (u i)^2) := by
    simpa using (Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) u)
  exact h.trans (mul_le_mul_of_nonneg_left H (Nat.cast_nonneg _))

theorem compensationProduct (du dv tu tv ku kv : ℝ)
    (hu : ku = -du+tu) (hv : kv = -dv+tv) :
    ku*kv = du*dv-tu*dv-du*tv+tu*tv := by rw [hu,hv]; ring

#print axioms jointCasimir
#print axioms kernelCentered
#print axioms shieldedPair
#print axioms patchedQuadratic
#print axioms compensationProduct
end D06.ForceCompensation110
