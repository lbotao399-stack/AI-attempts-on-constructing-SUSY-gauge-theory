import SeaFrames.Circle

/-! The two moving columns are computed in the actual charged basis. Both formulas hold even when the first diagonal entry of the rotation vanishes. -/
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

variable {a b : ℝ}

theorem first_column (h : a^2 + b^2 = 1) (i : Fin 3) :
    adjColor (wheel a b h) i 0 = ![a^2-b^2, -(2*a*b), 0] i := by
  unfold adjColor
  rw [show fundamental (wheel a b h) = diagSpin a b from rfl]
  fin_cases i <;>
    norm_num [traceReal, colorBasis, diagSpin, Matrix.trace, Matrix.mul_apply, Matrix.star_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] <;> ring

theorem second_column (h : a^2 + b^2 = 1) (i : Fin 3) :
    adjColor (wheel a b h) i 1 = ![2*a*b, a^2-b^2, 0] i := by
  unfold adjColor
  rw [show fundamental (wheel a b h) = diagSpin a b from rfl]
  fin_cases i <;>
    norm_num [traceReal, colorBasis, diagSpin, Matrix.trace, Matrix.mul_apply, Matrix.star_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] <;> ring

theorem color_sum (u v : SU2) (i j : Fin 3) :
    adjColor (u*v) i j = ∑ k, adjColor u i k * adjColor v k j := by
  apply Complex.ofReal_injective
  push_cast
  exact congrArg (fun A : Mat3 => A i j) (adjoint_mul u v)

#print axioms XuGap.SeaFrames.first_column
#print axioms XuGap.SeaFrames.second_column
#print axioms XuGap.SeaFrames.color_sum

end XuGap.SeaFrames
