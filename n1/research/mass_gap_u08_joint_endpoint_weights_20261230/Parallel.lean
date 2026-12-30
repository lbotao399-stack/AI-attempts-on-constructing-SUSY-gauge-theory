import Endpoint.Terminal
import ExteriorRead.Remainder

/-! The identified parallel scalar and the exact cost of subtracting it. Zero columns are allowed. -/
noncomputable section
namespace Endpoint
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Finset
variable {α σ : Type} [Fintype σ] {w : α → σ → ℝ}
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {b : α × σ → α × σ → ℂ}
  {Y : List (α × σ) → F} {a : α} {B : ℝ}
variable {C : α × σ → F → F} {p : α → σ → ℝ}
variable {A t X : ℝ} {x y : α} {l : List α} {Z : List (α × σ) → F}
  {b' : α × σ → α × σ → ℂ}

omit [NormedSpace ℂ F] in
theorem two_by_one (hw : ∀ a i, 0 ≤ w a i) {n : ℝ}
    (h : ∀ i j, n * ‖Z [(x,i),(y,j)]‖ ≤ ‖Y [(x,i)]‖ * ‖Y [(y,j)]‖) :
    n * value w Z [x,y] ≤ value w Y [x] * value w Y [y] := by
  simp only [value,run]
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum,mul_sum,mul_sum]
  refine sum_le_sum fun j _ => ?_
  convert mul_le_mul_of_nonneg_left (h i j) (mul_nonneg (hw x i) (hw y j)) using 1 <;> ring

omit [NormedSpace ℂ F] in
theorem residual_pair (hw : ∀ a i, 0 ≤ w a i) {m n T : ℝ}
    (hn : 0 < n) (hm : 0 < m)
    (hx : m*value w Y [x]^2 ≤ n*T) (hy : m*value w Y [y]^2 ≤ n*T)
    (h : ∀ i j, n * ‖Z [(x,i),(y,j)]‖ ≤ ‖Y [(x,i)]‖ * ‖Y [(y,j)]‖) :
    m * value w Z [x,y] ≤ T := by
  have a := two_by_one hw h
  apply le_of_mul_le_mul_left _ hn
  linarith only [hx,hy,mul_le_mul_of_nonneg_left a hm.le,
    mul_nonneg hm.le (sq_nonneg (value w Y [x] - value w Y [y]))]

open ExteriorRead
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem intrinsic {ξ v t : E} {a : ℂ} (U : Creator ξ)
    (eq : t = U.A v + a • ξ) :
    ⟪ξ, t⟫_ℂ = a * ⟪ξ,ξ⟫_ℂ ∧ ‖ξ‖*‖t - a • ξ‖ ≤ ‖U.A ξ‖ * ‖v‖ := by
  rw [eq,add_sub_cancel_right]
  exact ⟨parallel_identity _ _ _,creator_bound _ _⟩

#print axioms Endpoint.two_by_one
#print axioms Endpoint.residual_pair
#print axioms Endpoint.intrinsic

end Endpoint
end
