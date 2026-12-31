import LinkVolume.Chart

/-! A positive Haar patch, with each free coordinate in the fixed interval from minus one to one. -/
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

def cap : Set SU2 := {u | 1/2 < scalarPart u}

theorem cap_open : IsOpen cap := by
  have h : Continuous scalarPart := by
    have c := traceReal_continuous.comp fundamental_continuous
    convert c.div_const (2:ℝ) using 1
    ext u
    simp only [Function.comp_apply,scalar_trace]
    ring
  exact isOpen_lt continuous_const h

theorem cap_mass : 0 < gaugeHaar.real cap := by
  have a : (1:SU2) ∈ cap := by
    change 1/2 < ((1:Mat2) 0 0).re
    norm_num
  exact ENNReal.toReal_pos (cap_open.measure_pos gaugeHaar ⟨1,a⟩).ne'
    (measure_ne_top _ _)

theorem vec_bounded (u : SU2) (i : Fin 3) : |vec3 u i| ≤ 1 := by
  have h := (Finset.single_le_sum (f:=fun j => vec3 u j ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one,sq_abs]
  apply h.trans
  linarith [sphere u,sq_nonneg (scalarPart u)]

theorem vector_squares (x y : ℝ) (a : |x| ≤ 1) (b : |y| ≤ 1) :
    |x^2-y^2| ≤ 2*|x-y| := by
  rw [sq_sub_sq,abs_mul]
  exact mul_le_mul_of_nonneg_right ((abs_add_le x y).trans
    ((add_le_add a b).trans_eq (by norm_num))) (abs_nonneg _)

#print axioms LinkVolume.cap
#print axioms LinkVolume.cap_open
#print axioms LinkVolume.cap_mass
#print axioms LinkVolume.vec_bounded
#print axioms LinkVolume.vector_squares

end LinkVolume
end
