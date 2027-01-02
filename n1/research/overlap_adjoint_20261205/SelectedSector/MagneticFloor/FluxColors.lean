import Recon.Proof.FluxNonneg
import Mathlib

/-! The two lifts used in Periodic.omega_comm have no common
fixed colour. Evaluate the same two adjoint matrices before
lifting the product through the spin and site blocks. -/
noncomputable section
open Set Filter Topology MeasureTheory LatticeGap
open scoped Matrix Matrix.L2OpNorm BigOperators
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open ActualFiniteSU2OverlapU01 ActualU1WilsonFrameU01 ActualU1WilsonGapAlgebraU01
open ActualU1BlockShiftU01 ActualU1AdjointAlgebraU01 ActualU2GaugeMass ActualU2APShiftPower
open LatticeDag.Periodic
variable {n : ℕ} [NeZero n]

open ActualMicroscopicRowsU01

theorem flux_matrices :
    adMatrix Magnetic.omega0 = Matrix.diagonal ![1, -1, -1] ∧
    adMatrix Magnetic.omega1 = Matrix.diagonal ![-1, 1, -1] := by
  have d0 : adMatrix Magnetic.omega0 = Matrix.diagonal ![1, -1, -1] := by
    ext i j
    change ((-(1 / 2 : ℝ) * traceReal (colorBasis i * colorBasis 0 * colorBasis j * star (colorBasis 0)) : ℝ) : ℂ) = _
    fin_cases i <;> fin_cases j <;>
      simp [traceReal, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> norm_num
  have d1 : adMatrix Magnetic.omega1 = Matrix.diagonal ![-1, 1, -1] := by
    ext i j
    change ((-(1 / 2 : ℝ) * traceReal (colorBasis i * colorBasis 1 * colorBasis j * star (colorBasis 1)) : ℝ) : ℂ) = _
    fin_cases i <;> fin_cases j <;>
      simp [traceReal, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> norm_num
  exact ⟨d0,d1⟩

theorem flux_diagonal_sign (μ : Fin 4) :
    ∃ v : Fin 3 → ℂ, adMatrix (Magnetic.omega μ) = Matrix.diagonal v ∧
      ∀ i, v i = 1 ∨ v i = -1 := by
  fin_cases μ
  · exact ⟨_,flux_matrices.1,by intro i; fin_cases i <;> simp⟩
  · exact ⟨_,flux_matrices.2,by intro i; fin_cases i <;> simp⟩
  · exact ⟨1,adjoint_one.trans Matrix.diagonal_one.symm,fun _ => Or.inl rfl⟩
  · exact ⟨1,adjoint_one.trans Matrix.diagonal_one.symm,fun _ => Or.inl rfl⟩

theorem flux_color_product :
    (1 + adMatrix (Magnetic.omega 0)) * (1 + adMatrix (Magnetic.omega 1)) = 0 := by
  obtain ⟨d0,d1⟩ := flux_matrices
  change (1 + adMatrix Magnetic.omega0) * (1 + adMatrix Magnetic.omega1) = 0
  rw [d0,d1]
  rw [← Matrix.diagonal_one, Matrix.diagonal_add, Matrix.diagonal_add, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_zero]
  apply congrArg Matrix.diagonal
  funext i
  fin_cases i <;> norm_num

theorem flux_fiber_product :
    (1 + fiberColor (adMatrix (Magnetic.omega 0))) *
      (1 + fiberColor (adMatrix (Magnetic.omega 1))) = 0 := by
  have add (A : ColorM) : 1 + fiberColor A = fiberColor (1 + A) := by
    ext i j
    rw [← fiberColor_one]
    simp [fiberColor,Matrix.kronecker,Matrix.kroneckerMap,mul_add]
  rw [add,add,fiberColor_mul,flux_color_product]
  ext i j
  simp [fiberColor,Matrix.kronecker,Matrix.kroneckerMap]

omit [NeZero n] in
theorem flux_base (A : FiberM) :
    1 + blockShift (1 : Equiv.Perm (Site n)) (fun _ => A) =
      blockShift (1 : Equiv.Perm (Site n)) (fun _ => 1+A) := by
  rw [← blockShift_one (P := Site n) (F := Fin 4 × Fin 3)]
  ext i j
  by_cases he : j.1 = i.1 <;> simp [blockShift,he]

#print axioms XuGap.SelectedSector.flux_matrices
#print axioms XuGap.SelectedSector.flux_diagonal_sign
#print axioms XuGap.SelectedSector.flux_color_product
#print axioms XuGap.SelectedSector.flux_fiber_product
#print axioms XuGap.SelectedSector.flux_base
end XuGap.SelectedSector
