import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.Conditional
set_option maxHeartbeats 1000000


open Finset
open scoped InnerProductSpace
variable {ι α β E : Type*} [Fintype ι] [Fintype α] [Fintype β]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem basis_moment (e : α → E)
    (diag : ∀ i, ⟪e i,e i⟫_ℝ = 1)
    (off : ∀ i j, i ≠ j → ⟪e i,e j⟫_ℝ = 0)
    (c : α → ℝ) (i : α) :
    ⟪∑ j, c j • e j,e i⟫_ℝ = c i := by
  rw [sum_inner,sum_eq_single i]
  · rw [real_inner_smul_left,diag,mul_one]
  · intro j _ h
    rw [real_inner_smul_left,off j i h,mul_zero]
  · simp

/-- The pivot projection bound applies to the pushforward even for vector coefficients. -/
theorem probe_distance (e : α → E)
    (diag : ∀ i, ⟪e i,e i⟫_ℝ = 1)
    (off : ∀ i j, i ≠ j → ⟪e i,e j⟫_ℝ = 0)
    (T : E →ₗ[ℝ] X) (cap : ∀ i, ‖T (e i)‖ ≤ 1)
    {x y : E} (hx : ∃ a : α → ℝ, x = ∑ i, a i • e i)
    (hy : ∃ b : α → ℝ, y = ∑ i, b i • e i) :
    ‖T x - T y‖ ≤ ∑ i, |⟪x,e i⟫_ℝ - ⟪y,e i⟫_ℝ| := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  simp only [basis_moment e diag off,← map_sub,←sum_sub_distrib,←sub_smul]
  rw [map_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [map_smul,norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (cap i)

theorem moments_separate (e : α → E)
    (diag : ∀ i, ⟪e i,e i⟫_ℝ = 1)
    (off : ∀ i j, i ≠ j → ⟪e i,e j⟫_ℝ = 0)
    {x y : E} (hx : ∃ a : α → ℝ, x = ∑ i, a i • e i)
    (hy : ∃ b : α → ℝ, y = ∑ i, b i • e i)
    (same : ∀ i, ⟪x,e i⟫_ℝ = ⟪y,e i⟫_ℝ) : x = y := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact sum_congr rfl fun i _ => by
    rw [show a i = b i by simpa only [basis_moment e diag off] using same i]

#print axioms Overlap.Conditional.basis_moment
#print axioms Overlap.Conditional.probe_distance
#print axioms Overlap.Conditional.moments_separate

end Overlap.Conditional
