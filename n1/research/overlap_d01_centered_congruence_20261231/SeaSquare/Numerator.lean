import SeaSquare.Complement

/-! The branch can be taken in the real two-dimensional algebra of a height. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaSquare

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
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
open SeaMeasured
open SeaFour
open OriginalMeasure.Occupied (fieldKet field_read blade)
open SeaRoster
variable {n : ℕ} (A P : Op n) (z : ℝ)
variable (r : (A + star A) * P = (2 * (z : ℂ)^2) • P)
variable (m : A * star A * P = (z : ℂ)^2 • P)

include r m in
theorem num_square :
    (A + (z:ℂ) • 1) * (A + (z:ℂ) • 1) * P =
      (2 * (z:ℂ)^2 + 2 * (z:ℂ)) • (A*P) := by
  have e : A * A * P = (2 * (z:ℂ)^2) • (A*P) - ((z:ℂ)^2) • P := by
    calc
      _ = A * ((A + star A) * P) - A * star A * P := by noncomm_ring
      _ = _ := by rw [r,m,mul_smul_comm]
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
  rw [e]
  module

include r m in
theorem num_mod :
    (A + (z:ℂ) • 1) * star (A + (z:ℂ) • 1) * P =
      ((2 * (z:ℂ)^2 + 2 * (z:ℂ)) * (z:ℂ)) • P := by
  rw [star_add,star_smul,star_one,Complex.star_def,Complex.conj_ofReal]
  calc
    _ = A * star A * P + (z:ℂ) • ((A + star A) * P) + (z:ℂ)^2 • P := by
      simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
      module
    _ = _ := by rw [r,m]; module

#print axioms XuGap.SeaSquare.num_square
#print axioms XuGap.SeaSquare.num_mod

end XuGap.SeaSquare
