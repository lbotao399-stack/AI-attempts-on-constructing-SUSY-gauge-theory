import BoundaryWords.SpectralShare

/-! For orthogonal mass and kinetic parts the real trace of the mass insertion equals its squared Frobenius norm. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open XuGap.ActualU2GaugeMass XuGap.ActualU2VacuumSign XuGap.ActualU2PfaffianBinomial
open XuGap.ActualU2PfaffianCongruence XuGap.ActualU2AdmittedSkew
open XuGap.ActualU1SignScalarU01
open ThermalWords
variable {n : ℕ} [NeZero n] {U : Config n} {β m u s : ℝ} {k : ℕ}
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU1PolarityConvergenceU01
open XuGap.ActualU1AdmittedPolarityU01
variable {A : Op n} {t r : ℝ}
open scoped ComplexOrder
variable {B L : Op n}

omit [NeZero n] in
theorem trace_gram (A B L : Op n) (e : (A+B)*L = 1) (v : star A*B + star B*A = 0) :
    (B*L).trace.re = (star B * B * (L*star L)).trace.re := by
  have f : star (A*L) * (B*L) + star (B*L) * (A*L) = 0 := by
    have r := congrArg (fun M => star L * M * L) v
    simp only [mul_add,add_mul,mul_assoc,mul_zero,zero_mul] at r
    simp only [star_mul,mul_assoc]
    exact r
  rw [add_mul] at e
  rw [show A*L = 1-B*L by exact eq_sub_of_add_eq e,star_sub,star_one,sub_mul,mul_sub,
    one_mul,mul_one] at f
  have t : (star (B * L) * (B * L)).trace = (star B * B * (L*star L)).trace := by
    rw [star_mul,mul_assoc,Matrix.trace_mul_comm (star L)]
    simp only [mul_assoc]
  have w := congrArg (fun M => Matrix.trace M) f
  simp only [Matrix.trace_add,Matrix.trace_sub,Matrix.trace_zero,
    Matrix.star_eq_conjTranspose,Matrix.trace_conjTranspose] at w
  have c := congrArg Complex.re w
  simp only [Complex.add_re,Complex.sub_re,Complex.star_def,Complex.conj_re,Complex.zero_re] at c
  rw [← t,Matrix.star_eq_conjTranspose]
  linarith only [c]

omit [NeZero n] in
theorem inverse_gram (A L : Op n) (e : A*L=1) : (star A*A)⁻¹ = L * star L := by
  apply Matrix.inv_eq_right_inv
  rw [← mul_assoc,mul_assoc (star A) A L,e,mul_one,← star_mul,
    Matrix.mul_eq_one_comm.mp e,star_one]

#print axioms BoundaryWords.trace_gram
#print axioms BoundaryWords.inverse_gram

end BoundaryWords
end
