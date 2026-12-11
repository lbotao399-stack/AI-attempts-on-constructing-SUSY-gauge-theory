import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Rat.Defs

/- Finite Ward folding and signed-sector cancellation; no Wilson spectral estimate. -/
open scoped BigOperators
namespace D06SingleShear152
variable {X : Type*} [Fintype X]

theorem fold (s : X ≃ X) (v xi xj di dj : X → ℚ)
    (swap : ∀ h, xi (s h) * dj (s h) = xj h * di h) :
    (∑ h, v h * (-xj h * di h + xi h * dj h)) =
    ∑ h, (v (s h) - v h) * xj h * di h := by
  have hv : (∑ h, v h * (xi h * dj h)) = ∑ h, v (s h) * (xj h * di h) := by
    calc
      _ = ∑ h, v (s h) * (xi (s h) * dj (s h)) :=
        (Equiv.sum_comp s (fun h => v h * (xi h * dj h))).symm
      _ = _ := Finset.sum_congr rfl (fun h _ => by rw [swap h])
  calc
    _ = (∑ h, v h * (xi h * dj h)) - ∑ h, v h * (xj h * di h) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = _ := by
      rw [hv, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem compensated_ward (u rho t g d A B : ℚ)
  (chart : u * (rho * g - t) = 0) (ward : g*d = A+g*B) :
    u*t*d = (u*rho)*A + (u*t)*B := by
  calc
    _ = (u*rho)*(g*d) := by linear_combination -d * chart
    _ = _ := by rw [ward]; linear_combination B * chart

theorem eigenspace (s : X ≃ X) (v F : X → ℚ) (odd : ∀ h, F (s h) = -F h) :
    (∑ h, v h * F h) = ∑ h, ((v h - v (s h))/2) * F h := by
  have hs := Equiv.sum_comp s (fun h => v h * F h)
  have hneg : (∑ h, v (s h) * F h) = -(∑ h, v h * F h) := by
    rw [← hs, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun h _ => by rw [odd h]; ring)
  have he : 2*(∑ h, ((v h-v (s h))/2)*F h) =
      (∑ h, v h * F h) - ∑ h, v (s h)*F h := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hneg] at he
  linarith

/-- The differentiated nontrivial soft source zero, not a Ward-response bound. -/
theorem softJacobiZero (s : X ≃ X) (v rho xi sine prod : X → ℚ)
    (chart : ∀ h, (v (s h) - v h) * (rho h * xi h * sine h - prod h) = 0)
    (fixed : ∀ h, prod (s h) = prod h) :
    (∑ h, ((v (s h)-v h)*rho h)*xi h*sine h) = 0 := by
  have hs := Equiv.sum_comp s (fun h => v h * prod h)
  simp only [fixed] at hs
  calc
    _ = ∑ h, (v (s h) * prod h - v h * prod h) := by
      exact Finset.sum_congr rfl (fun h _ => by linear_combination chart h)
    _ = 0 := by rw [Finset.sum_sub_distrib,hs,sub_self]

#print axioms softJacobiZero

#print axioms fold
#print axioms compensated_ward
#print axioms eigenspace
end D06SingleShear152
