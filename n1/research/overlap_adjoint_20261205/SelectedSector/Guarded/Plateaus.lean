import Guarded.Radial

/-! The source radii are R, 2R and 8R for the rare plateau, interior plateau and outer edge. The rare support ends strictly inside the interior plateau. -/
namespace XuGap.Guarded
noncomputable section
open scoped BigOperators

open scoped ContDiff
variable {ι χ J : Type} [Fintype ι] [Fintype χ] (coord : J × χ ↪ ι)
    {R A B : ℝ} (j : J) (z : ι → ℝ)

variable {D : ℝ} (pos : 0 < R) (small : R < D) (strict : D < 2*R)

omit [Fintype ι] in
include pos small in
theorem no_event (outside : ¬ large coord R z j) :
    radial coord R D j z = 1 :=
  radial_one coord j z (by nlinarith) (le_of_not_ge outside)

omit [Fintype ι] in
include pos small strict in
theorem inside (nz : radial coord R D j z ≠ 0) :
    radial coord (2*R) (8*R) j z = 1 := by
  have lt : R^2 < D^2 := by nlinarith
  have lt' : (∑ i : χ, (z (coord (j,i)))^2) < D^2 :=
    lt_of_not_ge fun h => nz (radial_zero coord j z lt h)
  exact radial_one coord j z (by nlinarith) (by nlinarith)

omit [Fintype ι] in
include pos in
theorem interior (nz : radial coord (2*R) (8*R) j z ≠ 0) :
    (∑ i : χ, (z (coord (j,i)))^2) < (8*R)^2 :=
  lt_of_not_ge fun h => nz (radial_zero coord j z (by nlinarith) h)

end
end XuGap.Guarded
#print axioms XuGap.Guarded.no_event
#print axioms XuGap.Guarded.inside
#print axioms XuGap.Guarded.interior
