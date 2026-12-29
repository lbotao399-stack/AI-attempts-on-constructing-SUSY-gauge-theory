import GraphTransfer

noncomputable section
namespace Overlap.WeakGraph
set_option maxHeartbeats 1000000


open Finset

variable {ι E V : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Haar coefficients extract the fixed span with its entire vector output. -/
theorem extract_coefficient [DecidableEq ι] (a : ι → V →ₗ[ℝ] E) (b : ι → E →ₗ[ℝ] V)
    (h : ∀ i j x, a i (b j x) = if i = j then x else 0)
    (u : ι → E) (i : ι) : a i (∑ j, b j (u j)) = u i := by
  rw [map_sum]
  simp [h]

theorem coefficient_unique [DecidableEq ι] (a : ι → V →ₗ[ℝ] E) (b : ι → E →ₗ[ℝ] V)
    (h : ∀ i j x, a i (b j x) = if i = j then x else 0)
    (u w : ι → E) (eq : ∑ j, b j (u j) = ∑ j, b j (w j)) : u = w := by
  funext i
  simpa only [extract_coefficient a b h] using congrArg (a i) eq

/-- Reconstruct a derivative from the signed measure without a cost per summand. -/
theorem synthesis_price [DecidableEq ι] (a : ι → V →ₗ[ℝ] E) (b d : ι → E →ₗ[ℝ] V)
    (h : ∀ i j x, a i (b j x) = if i = j then x else 0)
    (A D : ι → ℝ) (hd : ∀ i, 0 ≤ D i)
    (ha : ∀ i v, ‖a i v‖ ≤ A i * ‖v‖) (he : ∀ i x, ‖d i x‖ ≤ D i * ‖x‖)
    (u : ι → E) :
    ‖∑ i, d i (u i)‖ ≤ (∑ i, D i * A i) * ‖∑ j, b j (u j)‖ := by
  apply finite_frame
  intro i
  have hu := ha i (∑ j, b j (u j))
  rw [extract_coefficient a b h u i] at hu
  rw [mul_assoc]
  exact (he i _).trans (mul_le_mul_of_nonneg_left hu (hd i))

theorem full_price [DecidableEq ι] (a : ι → V →ₗ[ℝ] E) (b d : ι → E →ₗ[ℝ] V)
    (h : ∀ i j x, a i (b j x) = if i = j then x else 0)
    (A D : ι → ℝ) (hA : ∀ i, 0 ≤ A i) (hd : ∀ i, 0 ≤ D i)
    (ha : ∀ i v, ‖a i v‖ ≤ A i * ‖v‖) (he : ∀ i x, ‖d i x‖ ≤ D i * ‖x‖)
    (u : ι → E) (v dv : V) (ε : ℝ)
    (hε : ‖v - ∑ j, b j (u j)‖ + ‖dv - ∑ j, d j (u j)‖ ≤ ε) :
    ‖dv‖ ≤ (∑ i, D i * A i) * ‖v‖ + (1 + ∑ i, D i * A i) * ε :=
  derivative_price _ _ _ _ _ _
    (sum_nonneg fun i _ => mul_nonneg (hd i) (hA i))
    (synthesis_price a b d h A D hd ha he u) hε

#print axioms Overlap.WeakGraph.extract_coefficient
#print axioms Overlap.WeakGraph.coefficient_unique
#print axioms Overlap.WeakGraph.synthesis_price
#print axioms Overlap.WeakGraph.full_price

end Overlap.WeakGraph
