import TwistFloor

/-!
# The two constant transition matrices act with the required three signs
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

open Finset
open XuGap.ActualFiniteSU2OverlapU01 (Config Site coord advance SU2 fundamental colorBasis)
open XuGap.MagneticSpin947 (Spin)
open XuGap.NativeFourierGradient947 (coordinateStep)
open XuGap.ActualMagneticSignedPaths (opposite)
variable {n : ℕ} [NeZero n]
open Matrix
open XuGap.NativePTransitions947
variable {j : Fin 3}

def realAxis (j : Fin 3) : Fin 3 → ℂ := Pi.single j 1

theorem basis_axis (j : Fin 3) : basisMat (realAxis j) = colorBasis j := by
  fin_cases j <;> simp [basisMat,realAxis,Pi.single_apply,Fin.sum_univ_three]

theorem axis_transition (i : Fin 4) (j : Fin 3) :
    ((gamma (Pi.single i 1)):Mat) * colorBasis j =
    crossSign j i • (colorBasis j * ((gamma (Pi.single i 1)):Mat)) := by
  fin_cases i <;> fin_cases j <;> ext k l <;> fin_cases k <;> fin_cases l <;>
    simp [gamma,Pi.single_apply,gamma1,gamma2,gamma1Mat,gamma2Mat,colorBasis,
      crossSign,Matrix.mul_apply,Fin.sum_univ_two]

omit [NeZero n] in
theorem axis_color (x : Site n) (i : Fin 4) (j : Fin 3) :
    fundamental (seam 1 (x,i)) * basisMat (realAxis j) * star (fundamental (seam 1 (x,i))) =
      (if (coord x i).val+1=n then crossSign j i else 1) • basisMat (realAxis j) := by
  have e : fundamental (seam 1 (x,i)) = (gamma (wind x i):Mat) := by
    rw [seam,Pi.one_apply,one_mul]
    rfl
  have a : fundamental (seam 1 (x,i)) * colorBasis j =
      (if (coord x i).val+1=n then crossSign j i else 1) •
        (colorBasis j * fundamental (seam 1 (x,i))) := by
    rw [e,wind]
    split
    · exact axis_transition i j
    · simp [gamma]
  have b : fundamental (seam 1 (x,i)) * star (fundamental (seam 1 (x,i))) = 1 :=
    (seam 1 (x,i)).val.property.2
  rw [basis_axis,a,smul_mul_assoc,mul_assoc,b,mul_one]

omit [NeZero n] in
theorem axis_spin (x : Site n) (i : Fin 4) (j : Fin 3) (v : Spin) :
    fiberAct (seam 1 (x,i)) (tint (realAxis j) v) =
      tint (realAxis j) ((if (coord x i).val+1=n then crossSign j i else 1) • v) := by
  apply color_ext
  intro k
  rw [color_action,tint_matrix,tint_matrix,map_smul,PiLp.smul_apply,mul_smul_comm,
    smul_mul_assoc,axis_color,smul_comm,smul_smul,smul_eq_mul]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.basis_axis
#print axioms XuGap.MagneticGrid.axis_transition
#print axioms XuGap.MagneticGrid.axis_color
#print axioms XuGap.MagneticGrid.axis_spin
