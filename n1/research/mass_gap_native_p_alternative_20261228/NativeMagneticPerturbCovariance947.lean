import XuGap.NativePTransitions947
import XuGap.NativeMagneticNeutralLift947
namespace XuGap.NativeMagneticPerturbCovariance947
noncomputable section
open Real Complex
open scoped BigOperators Matrix
open XuGap.NativePTransitions947 XuGap.NativeMagneticNeutralLift947
open XuGap.MagneticPhysicalSeam947 XuGap.MagneticMixedDerivatives947

theorem perturbColor_rotate (t:ℝ) (z:ℂ):
    diagonalRotation t*perturbColor z*diagonalRotation (-t)=
      perturbColor (Complex.exp (2*Complex.I*(t:ℂ))*z) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagonalRotation,perturbColor,Matrix.diagonal,Matrix.mul_apply,Fin.sum_univ_two,←Complex.exp_conj,Complex.exp_neg]
  · rw [show 2*Complex.I*(t:ℂ)=Complex.I*(t:ℂ)+Complex.I*(t:ℂ) by ring,Complex.exp_add]
    ring
  · simp only [map_ofNat]
    rw [show 2*Complex.I*(t:ℂ)=Complex.I*(t:ℂ)+Complex.I*(t:ℂ) by ring,Complex.exp_add,mul_inv]
    ring

theorem fundamental_axis_phase (j:Fin 4) (x:Vec):
    Complex.exp (2*Complex.I*(theta (Pi.single j 1) x:ℂ))=phase 1 2 j x:=by
  fin_cases j <;> simp [theta,phase,Pi.single_apply]
  all_goals (congr 1; push_cast; ring)

/-- Actual SU(2) Hermitian off-diagonal perturbation follows the
same fixed fundamental transition as the base connection; no
independently chosen neutral boundary condition enters. -/
theorem perturbation_fundamental_seam (j:Fin 4) (x:Vec):
    perturbColor (perturbPhi (x+e j)) =
      ((Omega (Pi.single j 1) x:U):XuGap.NativePTransitions947.Mat)*perturbColor (perturbPhi x)*
        ((Omega (Pi.single j 1) x)⁻¹:U) := by
  rw [perturbPhi_seam]
  change perturbColor (phase 1 2 j x*perturbPhi x)=
    diagonalRotation (theta (Pi.single j 1) x)*perturbColor (perturbPhi x)*
      diagonalRotation (-(theta (Pi.single j 1) x))
  rw [perturbColor_rotate,fundamental_axis_phase]

end
end XuGap.NativeMagneticPerturbCovariance947
#print axioms XuGap.NativeMagneticPerturbCovariance947.perturbColor_rotate
#print axioms XuGap.NativeMagneticPerturbCovariance947.fundamental_axis_phase
#print axioms XuGap.NativeMagneticPerturbCovariance947.perturbation_fundamental_seam
