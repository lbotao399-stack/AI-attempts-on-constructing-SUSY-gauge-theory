import SeaRecords.Result
import SeaRoots.Cross

/-! A countable family of explicit fundamental SU(2) rotations. Their first columns point along pairwise distinct unoriented lines in a coordinate plane. -/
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

open Complex

def diagSpin (a b : ℝ) : Mat2 := !![(a:ℂ) + b*I, 0; 0, (a:ℂ) - b*I]

theorem conjugate_diagonal (a b : ℝ) :
    ((a:ℂ) - b*I) * ((a:ℂ) + b*I) = (↑(a^2 + b^2) : ℂ) := by
  rw [mul_comm, ← sq_sub_sq, mul_pow, I_sq]
  push_cast
  ring

theorem diag_unit {a b : ℝ} (h : a^2 + b^2 = 1) :
    star (diagSpin a b) * diagSpin a b = 1 := by
  have d := conjugate_diagonal a b
  rw [h, ofReal_one] at d
  have d' := (mul_comm _ _).trans d
  have d₀ := d
  rw [sub_eq_add_neg] at d₀
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagSpin, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
      Matrix.star_apply, d₀, d']

theorem diag_det {a b : ℝ} (h : a^2 + b^2 = 1) :
    (diagSpin a b).det = 1 := by
  simp only [diagSpin, Matrix.det_fin_two]
  change ((a:ℂ) + b*I) * ((a:ℂ) - b*I) - 0*0 = 1
  rw [mul_comm, conjugate_diagonal, h]
  simp

def wheel (a b : ℝ) (h : a^2 + b^2 = 1) : SU2 :=
  ⟨⟨diagSpin a b, Matrix.mem_unitaryGroup_iff'.mpr (diag_unit h)⟩, diag_det h⟩

#print axioms XuGap.SeaFrames.diagSpin
#print axioms XuGap.SeaFrames.conjugate_diagonal
#print axioms XuGap.SeaFrames.diag_unit
#print axioms XuGap.SeaFrames.diag_det
#print axioms XuGap.SeaFrames.wheel

end XuGap.SeaFrames
