import XuGap.MatrixCollar
import XuGap.ActualMicroscopicRowsU01
import XuGap.AdjointColor

/-!
# The i-Pauli coordinates reverse the three imaginary quaternion axes

The coefficient is the real trace pairing used by the physical
generator, with the factor of two from its normalization intact.
-/

noncomputable section
open Matrix Equiv
open scoped Quaternion
namespace XuGap
open ActualFiniteSU2OverlapU01

def colorFlip : Perm (Fin 3) := Equiv.swap 0 2

theorem colorFlip_apply (i : Fin 3) : colorFlip i = ![2,1,0] i := by
  fin_cases i <;> rfl

def colorAxis (i : Fin 3) : ℍ := colorVector (Pi.single i 1)

theorem matrix_color_axis (i : Fin 3) :
    colorBasis i = spinDoublet (colorAxis (colorFlip i)) := by
  ext a b
  rw [colorFlip_apply]
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [colorBasis,spinDoublet,colorAxis,colorVector,Pi.single_apply,Complex.ext_iff]

theorem matrix_trace_coordinate (i : Fin 3) (q : ℍ) :
    -(1/2 : ℝ) * traceReal (spinDoublet (colorAxis i * q)) = colorCoords q i := by
  fin_cases i <;>
    simp [colorAxis,colorVector,colorCoords,traceReal,trace,Fin.sum_univ_two,spinDoublet,
      Pi.single_apply,Quaternion.mul_re] <;> ring

theorem matrix_color_real (u : GaugeSU) (a b : Fin 3) :
    ActualFiniteSU2OverlapU01.adjColor (matrixLink u) a b =
    realRotation u (colorFlip a) (colorFlip b) := by
  rw [ActualFiniteSU2OverlapU01.adjColor,matrix_color_axis,matrix_color_axis,
    matrixLink_fundamental,← spinDoublet_star,← spinDoublet_mul,← spinDoublet_mul,← spinDoublet_mul,
    mul_assoc,mul_assoc,matrix_trace_coordinate,← mul_assoc]
  rfl

theorem tuple_color (u : GaugeSU) (a b : Fin 3) :
    (ActualFiniteSU2OverlapU01.adjColor (matrixLink u) a b : ℂ) =
      XuGap.adjColor u (colorFlip a) (colorFlip b) := by
  rw [matrix_color_real,adjColor_apply]

end XuGap

#print axioms XuGap.colorFlip_apply
#print axioms XuGap.matrix_color_axis
#print axioms XuGap.matrix_trace_coordinate
#print axioms XuGap.matrix_color_real
#print axioms XuGap.tuple_color
