import SeaGeometry.Measured

/-! A scalar two-variable consequence of nonnegativity. It includes zero diagonal entries and needs no lower eigenvalue bound. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaWidths

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry

theorem discriminant {A B D : ℝ} (hA : 0 ≤ A)
    (h : ∀ t : ℝ, 0 ≤ t^2 * A + 2*t*B + D) : B^2 ≤ A*D := by
  rcases hA.eq_or_lt with ha|ha
  · subst A
    by_cases hb : B = 0
    · simp [hb]
    have bad := h (-(D+1)/(2*B))
    rw [mul_zero,zero_add] at bad
    have e : 2 * (-(D+1)/(2*B)) * B = -(D+1) := by
      field_simp
      ring
    rw [e] at bad
    linarith
  · have e : A * ((-B/A)^2 * A + 2*(-B/A)*B + D) = A*D-B^2 := by
      field_simp
      ring
    exact sub_nonneg.mp (e ▸ mul_nonneg ha.le (h (-B/A)) :
      0 ≤ A * D - B^2)

theorem bound_of_square {A B D : ℝ} (hA : 0 ≤ A)
    (h : B^2 ≤ A*D) : |B| ≤ Real.sqrt A * Real.sqrt D := by
  rw [← Real.sqrt_sq_eq_abs,← Real.sqrt_mul hA]
  exact Real.sqrt_le_sqrt h

#print axioms XuGap.SeaWidths.discriminant
#print axioms XuGap.SeaWidths.bound_of_square

end XuGap.SeaWidths
