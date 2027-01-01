import SeaRatio.Trace

/-! Real trace identity for the zero-mass envelope before projecting out any kernel. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRatio

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open ActualU1AdmittedPolarityU01
variable {n : ℕ} [NeZero n] {U : Config n} {β : ℝ} (adm : gaugeDensity β U ≠ 0)

include adm

theorem circle_rotor :
    (4:ℂ) • (1 - inverseEnergy U) = (2:ℂ) • (1 : Op n) - (rotorH U + star (rotorH U)) := by
  have h : Active β U 1 := ⟨adm,by norm_num,le_rfl⟩
  have a := circle h
  rw [rotor_linear,star_sub,star_smul,star_one,show star (2:ℂ) = 2 by simp]
  calc
    _ = (4:ℂ) • (1 : Op n) - (2:ℂ) • (inverseEnergy U + inverseEnergy U) := by module
    _ = _ := by rw [← a]; module

theorem rotor_trace :
    (Matrix.trace (absoluteH U * star (rotorH U))).re = (Matrix.trace (wilsonX U)).re := by
  have a : star (absoluteH U) = absoluteH U := by rw [← gram_root adm,star_mul,star_star]
  have e : absoluteH U * star (rotorH U) = star (wilsonX U) := by
    rw [← rotor_product adm,star_mul,a]
  rw [e,Matrix.star_eq_conjTranspose,Matrix.trace_conjTranspose,Complex.star_def,Complex.conj_re]

theorem envelope_trace :
    (Matrix.trace (absoluteH U * ((4:ℂ) • (1 - inverseEnergy U)))).re =
      2 * ((Matrix.trace (absoluteH U)).re - (Matrix.trace (wilsonX U)).re) := by
  rw [circle_rotor adm,mul_sub,mul_smul_comm,mul_one,mul_add,Matrix.trace_sub,Matrix.trace_smul,
    Matrix.trace_add,smul_eq_mul,Complex.sub_re,Complex.add_re,rotor_trace adm,
    Matrix.trace_mul_comm (absoluteH U) (rotorH U),rotor_product adm]
  norm_num [Complex.mul_re]
  ring

#print axioms XuGap.SeaRatio.circle_rotor
#print axioms XuGap.SeaRatio.rotor_trace
#print axioms XuGap.SeaRatio.envelope_trace

end XuGap.SeaRatio
