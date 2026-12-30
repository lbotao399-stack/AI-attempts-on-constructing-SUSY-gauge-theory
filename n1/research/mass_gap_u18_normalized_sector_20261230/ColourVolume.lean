import LatticeDag.Symmetry
import XuGap.ActualU1AdjointAlgebraU01

/-! The signed triple trace fixes the orientation of the literal
adjoint colour matrix. Orthogonality alone would not suffice. -/
noncomputable section
open LatticeGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualU1AdjointAlgebraU01
namespace PhysicalSector

set_option maxHeartbeats 2000000 in
theorem triple_trace (i j k : Fin 3) :
    Matrix.trace (colorBasis i * colorBasis j * colorBasis k) =
    ![!![0,0,0; 0,0,2; 0,-2,0], !![0,0,-2; 0,0,0; 2,0,0], !![0,2,0; -2,0,0; 0,0,0]] i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [colorBasis, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff]

set_option maxHeartbeats 1100000 in
theorem trace_det (M : Mat3) :
    Matrix.trace ((∑ i, M i 0 • colorBasis i) * (∑ j, M j 1 • colorBasis j) *
      (∑ k, M k 2 • colorBasis k)) = 2 * Matrix.det M := by
  simp only [Matrix.sum_mul, Matrix.mul_sum, smul_mul_assoc, mul_smul_comm,
    Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, triple_trace]
  simp [Fin.sum_univ_three, Matrix.det_fin_three]
  ring

theorem adjoint_det (u : SU2) : Matrix.det (adMatrix u) = 1 := by
  have h := trace_det (adMatrix u)
  unfold adMatrix at h
  rw [← adjoint_expand, ← adjoint_expand, ← adjoint_expand] at h
  have r (M N : Mat2) :
      fundamental u * M * star (fundamental u) * (fundamental u * N * star (fundamental u)) =
      fundamental u * (M * N) * star (fundamental u) := by
    rw [← mul_assoc, ← mul_assoc, mul_assoc (fundamental u * M), fund_unitaryL, mul_one]
    simp only [mul_assoc]
  rw [r, r, Matrix.trace_mul_comm, ← mul_assoc, fund_unitaryL, one_mul, triple_trace] at h
  apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
  rw [mul_one]
  exact h.symm

def colourTranspose (u : SU2) : Matrix (Fin 3) (Fin 3) ℝ := fun i j => adjColor u j i

set_option maxHeartbeats 600000 in
theorem transpose_special (u : SU2) :
    colourTranspose u ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  constructor
  · ext i j
    have e := congrArg (fun M : Mat3 => M i j) (adjoint_unitaryR u)
    apply Complex.ofReal_injective
    simpa [colourTranspose, adMatrix, Matrix.mul_apply, Matrix.one_apply, Matrix.star_eq_conjTranspose,
      apply_ite Complex.ofReal] using e
  have e := Matrix.det_transpose (adMatrix u)
  rw [adjoint_det] at e
  apply Complex.ofReal_injective
  change Complex.ofRealHom (Matrix.det (colourTranspose u)) = Complex.ofRealHom 1
  rw [RingHom.map_det, map_one]
  exact e

theorem colour_multiplication (u v : SU2) (a b : Fin 3) :
    (adjColor (u*v) a b : ℂ) = ∑ c, (adjColor u a c : ℂ) * adjColor v c b :=
  congrArg (fun M : Mat3 => M a b) (adjoint_mul u v)

#print axioms PhysicalSector.triple_trace
#print axioms PhysicalSector.trace_det
#print axioms PhysicalSector.adjoint_det
#print axioms PhysicalSector.colourTranspose
#print axioms PhysicalSector.transpose_special
#print axioms PhysicalSector.colour_multiplication
end PhysicalSector
