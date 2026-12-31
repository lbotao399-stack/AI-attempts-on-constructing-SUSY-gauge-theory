import ThermalWords.FromContact
import XuGap.ActualU1MatrixSpectralU01

/-! A change of orthonormal coordinates preserves the operator norm bound. The transpose belongs on the first leg of a skew kernel. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {N k : ℕ} {M D T X : Kernel N} {w : Fin k → Fin N}
variable {i j b : Fin N} {a z : ℂ}

theorem entry_le (M : Kernel N) (i j : Fin N) : ‖M i j‖ ≤ ‖M‖ := by
  let v := EuclideanSpace.single j (1:ℂ)
  have h := (PiLp.norm_apply_le _ i).trans (M.l2_opNorm_mulVec v)
  simpa [Matrix.mulVec,dotProduct,v,EuclideanSpace.single_apply, mul_ite] using h

theorem unit_det_norm (h : star T * T = 1) : ‖T.det‖ = 1 := by
  have p := congrArg (fun A : Kernel N => ‖A.det‖) h
  change ‖(Tᴴ * T).det‖ = ‖(1:Kernel N).det‖ at p
  rw [Matrix.det_mul,Matrix.det_conjTranspose,norm_mul,norm_star,Matrix.det_one,norm_one] at p
  nlinarith [norm_nonneg T.det]

theorem unit_transpose (h : star T * T = 1) : star Tᵀ * Tᵀ = 1 := by
  have q := congrArg Matrix.transpose (Matrix.mul_eq_one_comm.mp h)
  rw [Matrix.transpose_mul,Matrix.transpose_one] at q
  exact q

variable [NeZero N]

theorem unit_mul_bound (h : star T * T = 1) (X : Kernel N) : ‖X*T‖ ≤ ‖X‖ := by
  have hn := XuGap.ActualU1MatrixSpectralU01.unitary_norm T h
  simpa only [hn,mul_one] using norm_mul_le X T

theorem rotated_bound (h : star T * T = 1) (M : Kernel N) : ‖Tᵀ*M*T‖ ≤ ‖M‖ := by
  have hn := XuGap.ActualU1MatrixSpectralU01.unitary_norm Tᵀ (unit_transpose h)
  exact (unit_mul_bound h _).trans ((norm_mul_le _ _).trans (by rw [hn,one_mul]))

#print axioms ThermalWords.entry_le
#print axioms ThermalWords.unit_det_norm
#print axioms ThermalWords.unit_transpose
#print axioms ThermalWords.unit_mul_bound
#print axioms ThermalWords.rotated_bound

end ThermalWords
end
