import PathVariation
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Overlap.WeakGraph
set_option maxHeartbeats 1000000


def terminal (d g c : ℝ) := -(d*g*c/2)
def connector (h : ℝ) := -(h^4 / (h^2 * (3*h)^2))

theorem connector_price (h : ℝ) (hh : 0 < h) : connector h = -(1/9 : ℝ) := by
  unfold connector
  have hn : h ≠ 0 := ne_of_gt hh
  field_simp
  ring

/-- Signed field coefficients evaluated after the Haar transpose. -/
theorem ordinary_endpoint (d g c h : ℝ) (hh : 0 < h) :
    (terminal d g c) * (connector h) * (-1/3) = -(d*g*c/54) := by
  rw [connector_price h hh, terminal]
  ring

theorem equation_endpoint (d g c h a : ℝ) (hh : 0 < h) :
    (terminal d g c / a) * (connector h) * (-1/3) = -(d*g*c/(54*a)) := by
  rw [connector_price h hh, terminal]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem relative_price (d g c h a : ℝ) (ha : a ≠ 0) :
    a * ((terminal d g c / a) * (connector h) * (-1/3)) =
      (terminal d g c) * (connector h) * (-1/3) := by
  rw [← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ ha]

theorem row_moment (x y z : ℝ) (he : x = y) (he' : y = z) (h : x+y+z = 1) :
    x = 1/3 := by linarith

/-- The two partial derivatives cancel on the diagonal. -/
theorem diagonal_joint (v : ℝ) (n : ℕ) :
    v * (n : ℝ) + v * (-(n : ℝ)) = 0 := by ring

theorem partial_unbounded (v : ℝ) (hv : v ≠ 0) (C : ℝ) :
    ∃ n : ℕ, C < |v * (n : ℝ)| := by
  obtain ⟨n,hn⟩ := exists_nat_gt (C / |v|)
  refine ⟨n, ?_⟩
  rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ n), mul_comm]
  exact (div_lt_iff₀ (abs_pos.mpr hv)).mp hn

/-- Even a functional with unprescribed support cannot give the first-copy values. -/
theorem no_bounded_partial {α : Type*} (Y : ℕ → α → ℝ)
    (hY : ∀ n x, |Y n x| ≤ 1) (v : ℝ) (hv : v ≠ 0) :
    ¬ ∃ (T : (α → ℝ) → ℝ) (C : ℝ),
      (∀ f, (∀ x, |f x| ≤ 1) → |T f| ≤ C) ∧ ∀ n, T (Y n) = v * n := by
  rintro ⟨T, C, h, k⟩
  obtain ⟨n, hn⟩ := partial_unbounded v hv C
  have a := h (Y n) (hY n)
  rw [k] at a
  exact (not_lt_of_ge a) hn

#print axioms Overlap.WeakGraph.terminal
#print axioms Overlap.WeakGraph.connector
#print axioms Overlap.WeakGraph.connector_price
#print axioms Overlap.WeakGraph.ordinary_endpoint
#print axioms Overlap.WeakGraph.equation_endpoint
#print axioms Overlap.WeakGraph.relative_price
#print axioms Overlap.WeakGraph.row_moment
#print axioms Overlap.WeakGraph.diagonal_joint
#print axioms Overlap.WeakGraph.partial_unbounded
#print axioms Overlap.WeakGraph.no_bounded_partial

end Overlap.WeakGraph
