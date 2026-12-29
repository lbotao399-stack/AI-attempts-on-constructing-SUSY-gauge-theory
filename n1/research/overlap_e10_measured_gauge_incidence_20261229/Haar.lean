import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.GaugeIncidence
set_option maxHeartbeats 1000000

open Finset

variable {G : Type*} [Group G] {V : Type*} [AddCommMonoid V]

/-- One variable is read as often as needed inside f. -/
theorem shared_sum [Fintype G] (l r : G) (f : G → V) :
    ∑ g : G, f (l * g * r) = ∑ g : G, f g :=
  Equiv.sum_comp ((Equiv.mulLeft l).trans (Equiv.mulRight r)) f

theorem shared_reversal [Fintype G] (l r : G) (f : G → V) :
    ∑ g : G, f (l * g⁻¹ * r) = ∑ g : G, f g := by
  rw [← shared_sum l r f]
  exact Equiv.sum_comp (Equiv.inv G) (fun g => f (l * g * r))

theorem simultaneous [Fintype G] (l r : G) (f : G → G → V) :
    ∑ g : G, f (l * g * r) (r⁻¹ * g⁻¹ * l⁻¹) =
      ∑ g : G, f g (g⁻¹) := by
  simpa only [mul_inv_rev, mul_assoc] using shared_sum l r (fun g => f g g⁻¹)

/-- Integrating the long variable preserves rotation at a short end. -/
theorem short_end [Fintype G] (f : G → G → V)
    (h : ∀ a g x, f (g * a⁻¹) (a * x) = f g x) (x y : G) :
    ∑ g : G, f g x = ∑ g : G, f g y := by
  let a := y * x⁻¹
  have ha : a * x = y := by simp [a, mul_assoc]
  calc
    ∑ g : G, f g x = ∑ g : G, f (g * a⁻¹) (a * x) :=
      sum_congr rfl (fun g _ => (h a g x).symm)
    _ = ∑ g : G, f g y := by
      rw [ha]
      exact Equiv.sum_comp (Equiv.mulRight a⁻¹) (fun g => f g y)

/-- A gauge rotation at a vertex on a two-edge path keeps the whole
    product. With both ends fixed one cannot erase either edge. -/
theorem bridge (a x y : G) : (x * a⁻¹) * (a * y) = x * y := by
  simp [mul_assoc]

theorem fixed_product_fiber (x y s t : G) (he : x * y = s * t) :
    ∃ a : G, x * a⁻¹ = s ∧ a * y = t := by
  refine ⟨s⁻¹ * x, ?_, ?_⟩
  · simp [← mul_assoc]
  · rw [mul_assoc, he, ← mul_assoc, inv_mul_cancel, one_mul]

theorem leaf_invariant {W : Type*} (f : G → W)
    (h : ∀ a x, f (a * x) = f x) (x y : G) : f x = f y := by
  simpa [mul_assoc] using h (x * y⁻¹) y

#print axioms Overlap.GaugeIncidence.shared_sum
#print axioms Overlap.GaugeIncidence.shared_reversal
#print axioms Overlap.GaugeIncidence.simultaneous
#print axioms Overlap.GaugeIncidence.short_end
#print axioms Overlap.GaugeIncidence.bridge
#print axioms Overlap.GaugeIncidence.fixed_product_fiber
#print axioms Overlap.GaugeIncidence.leaf_invariant

end Overlap.GaugeIncidence
