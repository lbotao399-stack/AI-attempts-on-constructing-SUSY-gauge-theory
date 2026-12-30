import SeaFrames.Columns

/-! Distinct nonnegative parameters give disjoint tests unless the whole two-coordinate projection vanishes. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFrames

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry SeaWidths
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords

def scale (t : ℝ) := (Real.sqrt (1 + t^2))⁻¹

theorem scale_pos (t : ℝ) : 0 < scale t := by
  unfold scale
  positivity

theorem circle_eq (t : ℝ) : scale t ^ 2 + (t * scale t) ^ 2 = 1 := by
  rw [mul_pow, ← one_add_mul, scale, inv_pow, Real.sq_sqrt (by positivity)]
  exact mul_inv_cancel₀ (by positivity)

def sweep (t : ℝ) := wheel (scale t) (t * scale t) (circle_eq t)

theorem sweep_first (u : SU2) (i : Fin 3) (t : ℝ) :
    adjColor (u * sweep t) i 0 =
      ((1-t^2) * adjColor u i 0 - 2*t * adjColor u i 1) * scale t ^ 2 := by
  rw [color_sum, Fin.sum_univ_three]
  simp only [sweep, first_column]
  simp
  ring

theorem sweep_second (u : SU2) (i : Fin 3) (t : ℝ) :
    adjColor (u * sweep t) i 1 =
      (2*t * adjColor u i 0 + (1-t^2) * adjColor u i 1) * scale t ^ 2 := by
  rw [color_sum, Fin.sum_univ_three]
  simp only [sweep, second_column]
  simp
  ring

theorem transverse {u : SU2} {i : Fin 3} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hne : s ≠ t) (e : adjColor (u * sweep s) i 0 = 0)
    (d : adjColor (u * sweep t) i 0 = 0) : adjColor (u * sweep s) i 1 = 0 := by
  rw [sweep_first] at e d
  have E := (mul_eq_zero.mp e).resolve_right (pow_ne_zero _ (scale_pos s).ne')
  have D := (mul_eq_zero.mp d).resolve_right (pow_ne_zero _ (scale_pos t).ne')
  have nz : (t-s) * (1+s*t) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (Ne.symm hne)) (by positivity)
  have h0 : adjColor u i 0 = 0 := by
    apply (mul_eq_zero.mp (show (t-s)*(1+s*t)*adjColor u i 0 = 0 from ?_)).resolve_left nz
    linear_combination t * E - s * D
  have h1 : adjColor u i 1 = 0 := by
    apply (mul_eq_zero.mp (show (t-s)*(1+s*t)*adjColor u i 1 = 0 from ?_)).resolve_left nz
    linear_combination ((1-t^2)/2) * E - ((1-s^2)/2) * D
  rw [sweep_second, h0, h1]
  simp

#print axioms XuGap.SeaFrames.scale
#print axioms XuGap.SeaFrames.scale_pos
#print axioms XuGap.SeaFrames.circle_eq
#print axioms XuGap.SeaFrames.sweep
#print axioms XuGap.SeaFrames.sweep_first
#print axioms XuGap.SeaFrames.sweep_second
#print axioms XuGap.SeaFrames.transverse

end XuGap.SeaFrames
