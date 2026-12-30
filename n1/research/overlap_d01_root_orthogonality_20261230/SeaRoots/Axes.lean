import SeaRoots.Site

/-! Three half-turns in the actual adjoint color basis. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRoots

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows

open Complex

theorem basis_unit (a : Fin 3) : star (colorBasis a) * colorBasis a = 1 := by
  rw [colorBasis_skew]
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [colorBasis,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,I_sq]

theorem basis_det (a : Fin 3) : (colorBasis a).det = 1 := by
  fin_cases a <;> norm_num [colorBasis,Matrix.det_fin_two,I_sq]

def axis (a : Fin 3) : SU2 :=
  ⟨⟨colorBasis a, Matrix.mem_unitaryGroup_iff'.mpr (basis_unit a)⟩, basis_det a⟩

theorem basis_half_turn (a b : Fin 3) :
    fundamental (axis a) * colorBasis b * star (fundamental (axis a)) =
      if a = b then colorBasis b else -colorBasis b := by
  change colorBasis a * colorBasis b * star (colorBasis a) = _
  rw [colorBasis_skew]
  fin_cases a <;> fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [colorBasis,Matrix.mul_apply,Fin.sum_univ_two,I_sq]


theorem axis_entry (a b c : Fin 3) :
    adMatrix (axis a) b c = (if a = b then (1:ℂ) else -1) * (1 : Mat3) b c := by
  have hn : colorCoeff (-colorBasis c) b = -colorCoeff (colorBasis c) b := by
    simpa using colorCoeff_smul (-1) (colorBasis c) b
  unfold adMatrix
  rw [adjColor_eq_colorCoeff,basis_half_turn,Matrix.one_apply]
  by_cases e : b = c
  · subst c
    by_cases h : a = b <;> simp [h,hn,colorCoeff_basis]
  · by_cases h : a = c <;> simp [h,e,hn,colorCoeff_basis]

#print axioms XuGap.SeaRoots.basis_unit
#print axioms XuGap.SeaRoots.basis_det
#print axioms XuGap.SeaRoots.axis
#print axioms XuGap.SeaRoots.basis_half_turn
#print axioms XuGap.SeaRoots.axis_entry

end XuGap.SeaRoots
