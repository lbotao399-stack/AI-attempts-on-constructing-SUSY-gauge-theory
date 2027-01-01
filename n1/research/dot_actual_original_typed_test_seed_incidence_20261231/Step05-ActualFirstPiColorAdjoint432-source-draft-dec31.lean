import OriginalActualRepairCompactAngle851
import XuGap.ActualU1AdjointAlgebraU01

/-! Actual native SU2 pi rotations in iPauli color directions.
The literal group element i sigma_a fixes its own Lie basis and
negates the other two. This is the exact finite symmetry used
for first-order local determinant color cancellation. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualRepairCompactAngle851
open scoped Matrix

def actualFirstPiColorGroup432 (a:Fin 3):SU2:=
  unitQuat 0 (if a=2 then 1 else 0) (if a=1 then 1 else 0) (if a=0 then 1 else 0)
    (by fin_cases a <;> norm_num)

theorem actualFirstPiColorGroupMatrix432 (a:Fin 3):
    fundamental (actualFirstPiColorGroup432 a)=colorBasis a:=by
  unfold actualFirstPiColorGroup432
  rw [unitQuat_fund]
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;> norm_num [quat,colorBasis]

theorem actualFirstPiColorBasisConjugate432 (a b:Fin 3):
    colorBasis a*colorBasis b*star (colorBasis a)=
      if a=b then colorBasis b else -colorBasis b:=by
  ext i j
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [colorBasis,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two]

theorem actualFirstPiColorAdjoint432 (a b c:Fin 3):
    adjColor (actualFirstPiColorGroup432 a) b c=
      if b=c then (if a=c then 1 else -1) else 0:=by
  rw [adjColor_eq_colorCoeff,actualFirstPiColorGroupMatrix432,
    actualFirstPiColorBasisConjugate432]
  have hn:colorCoeff (-colorBasis c) b= -colorCoeff (colorBasis c) b:=by
    simpa using colorCoeff_smul (-1:ℝ) (colorBasis c) b
  by_cases h:a=c <;> simp [h,colorCoeff_basis,hn]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstPiColorAdjoint432
