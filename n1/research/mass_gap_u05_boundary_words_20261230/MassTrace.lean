import BoundaryWords.TraceAlgebra

/-! The physical mass times the real trace of the overlap mass insertion uses only the massive inverse. -/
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

def massReading (m : ℝ) (U : Config n) :=
  m * ((1-overlap U) * (massive U m)⁻¹).trace.re

theorem mass_gram (h : gaugeDensity β U ≠ 0) (p : 0 < m) (b : m ≤ 1) :
    massReading m U =
      (((m^2:ℝ):ℂ) • (1-normalSquare U) *
        (star (massive U m)*massive U m)⁻¹).trace.re := by
  let B := (m:ℂ) • (1-overlap U)
  have u : star (m:ℂ) = m := Complex.conj_ofReal _
  have e : (overlap U+B) * (massive U m)⁻¹ = 1 := by
    dsimp only [B]
    rw [← mass_split,Matrix.inv_eq_right_inv (frame_right h p b),frame_right h p b]
  have v : star (overlap U)*B + star B * overlap U = 0 := by
    dsimp only [B]
    rw [mul_smul_comm,star_smul,u,smul_mul_assoc,← smul_add,normal_partition h,smul_zero]
  have t := trace_gram _ _ _ e v
  rw [← mass_split] at e
  have j : star B * B = ((m^2:ℝ):ℂ) • (1-normalSquare U) := by
    dsimp only [B]
    rw [star_smul,u,smul_mul_assoc,mul_smul_comm,smul_smul,
      eq_sub_iff_add_eq'.mpr (physical_pair h),Complex.ofReal_pow,pow_two]
  rw [inverse_gram _ _ e,← j,← t]
  simp [massReading,B,smul_mul_assoc,Matrix.trace_smul]

#print axioms BoundaryWords.massReading
#print axioms BoundaryWords.mass_gram

end BoundaryWords
end
