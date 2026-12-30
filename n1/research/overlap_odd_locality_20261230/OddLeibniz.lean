import BalanceMixed

/-!
# Derivative bounds for the product of two test functions
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace OddLocal
variable {T : Theory}

open Set
def cost (χ f : Test) (k n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) *
    SchwartzMap.seminorm ℂ 0 i χ * SchwartzMap.seminorm ℂ k (n-i) f

theorem cost_nonneg (χ f : Test) (k n : ℕ) : 0 ≤ cost χ f k n :=
  Finset.sum_nonneg fun i _ => by positivity

theorem product_bound (χ f g : Test) (k n : ℕ)
    (v : E4 → ℂ) (cv : ContDiff ℝ ∞ v)
    (hv : ∀ i x, ‖iteratedFDeriv ℝ i v x‖ ≤ SchwartzMap.seminorm ℂ 0 i χ)
    (h : ∀ x, g x = v x * f x) :
    SchwartzMap.seminorm ℂ k n g ≤ cost χ f k n := by
  refine SchwartzMap.seminorm_le_bound ℂ k n g (cost_nonneg _ _ _ _) fun x => ?_
  rw [show (⇑g) = fun y => v y * f y from funext h]
  have u := norm_iteratedFDeriv_mul_le (cv.of_le (by exact_mod_cast le_top)) (f.smooth n) x (n := n) le_rfl
  apply (mul_le_mul_of_nonneg_left u (pow_nonneg (norm_nonneg _) k)).trans
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm (‖x‖ ^ k)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hv i x) (Nat.cast_nonneg _))
    (SchwartzMap.le_seminorm ℂ k (n-i) f x) (by positivity) (by positivity)

#print axioms OddLocal.cost
#print axioms OddLocal.cost_nonneg
#print axioms OddLocal.product_bound
end OddLocal
