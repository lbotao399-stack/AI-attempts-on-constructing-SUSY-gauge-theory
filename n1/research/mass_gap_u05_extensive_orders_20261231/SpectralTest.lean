import LinkVolume.GramStability
import BoundaryWords.Fourth

/-! Rank-one diagonal tests convert the trace inequality into pointwise bounds on every squared eigenvalue. -/
noncomputable section
namespace LinkVolume
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped Matrix Matrix.L2OpNorm ComplexOrder BigOperators
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1WilsonGapAlgebraU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU2GaugeMass XuGap.ActualU2APShiftPower
open XuGap.ActualU2FlatKinetic XuGap.ActualU2FlatInvertibility
open XuGap.ActualU2GWAlgebra XuGap.ActualU2PfaffianBinomial
variable {n : ℕ} [NeZero n] {U V : Config n} {A B T : Op n}
variable {k : ℕ} {μ : Fin 4} {β δ r t : ℝ}
open SeaDisk
open XuGap.ActualU1SignScalarU01
open scoped Classical
open BoundaryWords XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU2VacuumSign

def projector (i : Slot n) : Op n :=
  Matrix.diagonal (fun j => if j=i then (1:ℂ) else 0)

omit [NeZero n] in
theorem projector_star (i : Slot n) : star (projector i) = projector i := by
  ext j k
  by_cases a : j=k
  · subst k
    simp [projector,Matrix.star_apply,apply_ite]
  · simp [projector,Matrix.star_apply,Matrix.diagonal_apply,a,Ne.symm a]

omit [NeZero n] in
theorem projector_size (i : Slot n) : squareSum (projector i) = 1 := by
  rw [squareSum,projector_star]
  simp [projector, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]

omit [NeZero n] in
theorem projector_trace (i : Slot n) (d : Slot n → ℝ) :
    ((star (projector i) * Matrix.diagonal (fun j => (d j:ℂ)) * projector i).trace).re =
      d i := by
  rw [projector_star]
  simp [projector,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal]

omit [NeZero n] in
theorem spectral_test (u : star B*B = 1) {d : Slot n → ℝ}
    (h : star A*A = spec B d) (i : Slot n) :
    squareSum (A * (B * projector i)) = d i := by
  rw [squareSum,star_mul,← mul_assoc _ A,mul_assoc _ (star A) A,h,spec,star_mul]
  simp only [mul_assoc, ← mul_assoc (star B) B,u,one_mul]
  rw [← mul_assoc]
  exact projector_trace i d

#print axioms LinkVolume.projector
#print axioms LinkVolume.projector_star
#print axioms LinkVolume.projector_size
#print axioms LinkVolume.projector_trace
#print axioms LinkVolume.spectral_test

end LinkVolume
end
