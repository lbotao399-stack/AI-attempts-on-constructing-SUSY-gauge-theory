import LinkVolume.Collar

/-! A three-coordinate chart on a fixed open cap of the actual SU(2) group. The fundamental chord is the Euclidean top-row distance. -/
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
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1AdjointChordU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1MatrixSpectralU01
open MeasureTheory XuGap.ActualU1GaugeContinuityU01
variable {c ε : ℝ} {u v : SU2} {P Q : Mat2}

def scalarPart (u : SU2) : ℝ := (fundamental u 0 0).re
def vec3 (u : SU2) : Fin 3 → ℝ :=
  ![(fundamental u 0 0).im,(fundamental u 0 1).re,(fundamental u 0 1).im]

theorem scalar_trace (u : SU2) : traceReal (fundamental u) = 2*scalarPart u := by
  have h := congrArg (fun A : Mat2 => A 1 1) (fundamental_form u)
  simp [traceReal,Matrix.trace,Fin.sum_univ_two,h,scalarPart]
  ring

theorem scalar_product (u v : SU2) :
    scalarPart (u⁻¹*v) = scalarPart u * scalarPart v + ∑ i, vec3 u i * vec3 v i := by
  have h (x : SU2) := congrArg (fun A : Mat2 => A 1 0) (fundamental_form x)
  simp [scalarPart,fund_mul,fund_inv,Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_three,
    Matrix.star_apply,h,vec3,Complex.mul_re]
  ring

theorem sphere (u : SU2) : scalarPart u ^ 2 + ∑ i, vec3 u i ^ 2 = 1 := by
  have h := scalar_product u u
  rw [inv_mul_cancel,show scalarPart 1 = 1 by
    change ((1:Mat2) 0 0).re = 1
    simp] at h
  simpa only [pow_two] using h.symm

theorem chord_square (u v : SU2) : ‖1-fundamental (u⁻¹*v)‖^2 =
    (scalarPart u-scalarPart v)^2 + ∑ i, (vec3 u i - vec3 v i)^2 := by
  rw [fundamental_chord_sq,scalar_trace,scalar_product]
  have h := sphere u
  have t := sphere v
  simp only [Fin.sum_univ_three] at h t ⊢
  linarith

#print axioms LinkVolume.scalarPart
#print axioms LinkVolume.vec3
#print axioms LinkVolume.scalar_trace
#print axioms LinkVolume.scalar_product
#print axioms LinkVolume.sphere
#print axioms LinkVolume.chord_square

end LinkVolume
end
