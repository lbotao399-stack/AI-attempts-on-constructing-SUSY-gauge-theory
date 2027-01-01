import SeaMoment.Square

/-! Exact trace of the Wilson kernel compressed to one full overlap height. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaMoment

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
variable {n : ℕ} [NeZero n] {U : Config n} {β x y c : ℝ}

theorem projection_product (U : Config n) (c : ℝ) (A : Op n) :
    product (heightProjection U c) (A * heightProjection U c) =
    (Matrix.trace (A * heightProjection U c)).re := by
  rw [product,height_self, Matrix.trace_mul_comm (heightProjection U c),mul_assoc,height_idem]

variable (adm : gaugeDensity β U ≠ 0)
include adm

theorem rotor_trace_at (c : ℝ) :
    (Matrix.trace (absoluteH U * star (rotorH U) * heightProjection U c)).re =
    (Matrix.trace (wilsonX U * heightProjection U c)).re := by
  have a : star (absoluteH U) = absoluteH U := by rw [← gram_root adm,star_mul,star_star]
  have e : absoluteH U * star (rotorH U) = star (wilsonX U) := by
    rw [← rotor_product adm,star_mul,a]
  have d := height_self U c
  rw [e,Matrix.trace_mul_comm,← d,← star_mul,Matrix.star_eq_conjTranspose,
    Matrix.trace_conjTranspose,Complex.star_def,Complex.conj_re,d]

theorem rotor_swap_at (c : ℝ) :
    Matrix.trace (absoluteH U * rotorH U * heightProjection U c) =
    Matrix.trace (wilsonX U * heightProjection U c) := by
  have ax : Active β U 1 := ⟨adm,one_pos,le_rfl⟩
  rw [mul_assoc,(rotor_projection ax c).eq,← mul_assoc,Matrix.trace_mul_comm,
    ← mul_assoc,rotor_product adm]

theorem compressed (c : ℝ) :
    product (heightProjection U c) (wilsonX U * heightProjection U c) =
      (2*c^2-1) * magnitude U c := by
  have h := envelope_projection U c
  rw [circle_rotor adm,mul_sub,mul_smul_comm,mul_one,mul_add,sub_mul,smul_mul_assoc,
    add_mul,Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add,smul_eq_mul,
    Complex.sub_re,Complex.add_re,rotor_trace_at adm,rotor_swap_at adm] at h
  norm_num [SeaRatio.envelope,magnitude,Complex.mul_re] at h
  rw [projection_product,magnitude]
  linarith only [h]

#print axioms XuGap.SeaMoment.projection_product
#print axioms XuGap.SeaMoment.rotor_trace_at
#print axioms XuGap.SeaMoment.rotor_swap_at
#print axioms XuGap.SeaMoment.compressed

end XuGap.SeaMoment
