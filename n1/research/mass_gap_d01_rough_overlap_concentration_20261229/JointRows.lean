import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

/-!
The two rows in Faces (5). Use the underlying real Hilbert spaces
of the spinors. The hypothesis on the mixed row is the quadrant
cancellation and the two diagonal rows have their actual factors.
-/
open scoped InnerProductSpace
namespace Overlap.Rough

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

theorem stacked_rows (M N : X → Y) (U V : Y → X)
    (mu : ∀ x y, ⟪x,U y⟫_ℝ = ⟪M x,y⟫_ℝ)
    (nv : ∀ x y, ⟪x,V y⟫_ℝ = ⟪N x,y⟫_ℝ)
    (mm : ∀ y, M (U y) = (6:ℝ) • y)
    (nn : ∀ y, N (V y) = (12:ℝ) • y)
    (mn : ∀ y, M (V y) = 0)
    (x : X) : 2 * ‖M x‖ ^ 2 + ‖N x‖ ^ 2 ≤ 12 * ‖x‖ ^ 2 := by
  have cross : ∀ y z, ⟪U y,V z⟫_ℝ = 0 := by
    intro y z
    rw [real_inner_comm, mu, mn, inner_zero_left]
  have h := sq_nonneg ‖(12:ℝ) • x - ((2:ℝ) • U (M x) + V (N x))‖
  rw [norm_sub_sq_real, norm_add_sq_real, norm_smul, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 12),
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    real_inner_smul_left, real_inner_smul_left, cross, inner_add_right,
    real_inner_smul_right, mu, nv, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    mul_pow (2:ℝ) ‖U (M x)‖, ← real_inner_self_eq_norm_sq (U (M x)), mu, mm, real_inner_smul_left,
    real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq (V (N x)), nv,
    nn, real_inner_smul_left, real_inner_self_eq_norm_sq] at h
  linarith

theorem difference_row (M N : X → Y) (U V : Y → X)
    (mu : ∀ x y, ⟪x,U y⟫_ℝ = ⟪M x,y⟫_ℝ)
    (nv : ∀ x y, ⟪x,V y⟫_ℝ = ⟪N x,y⟫_ℝ)
    (mm : ∀ y, M (U y) = (6:ℝ) • y)
    (nn : ∀ y, N (V y) = (12:ℝ) • y)
    (mn : ∀ y, M (V y) = 0)
    (x : X) : ‖M x - N x‖ ^ 2 ≤ 18 * ‖x‖ ^ 2 := by
  let y := M x - N x
  have h1 : ‖U y - V y‖ ^ 2 = 18 * ‖y‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm, mu, mn, inner_zero_left,
      ← real_inner_self_eq_norm_sq (U y), ← real_inner_self_eq_norm_sq (V y),
      mu, nv, mm, nn, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    ring
  have h2 : ⟪x, U y - V y⟫_ℝ = ‖y‖ ^ 2 := by
    rw [inner_sub_right, mu, nv, ← inner_sub_left, real_inner_self_eq_norm_sq]
  have h := sq_nonneg ‖(18:ℝ) • x - (U y - V y)‖
  rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 18),
    real_inner_smul_left, h1, h2] at h
  change ‖y‖ ^ 2 ≤ _
  linarith

#print axioms Overlap.Rough.stacked_rows
#print axioms Overlap.Rough.difference_row

end Overlap.Rough
