import SeaIsotropy.Uniform

/-! The balanced scale for the whole inner half interval, including a fixed window cost. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaIsotropy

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

def splitRadius (r : FixedRegulator) (y : ℝ) := Real.sqrt 6 * (r.geometry.n:ℝ)^2*y/2

theorem radius_pos (r : FixedRegulator) {y : ℝ} (hy : 0 < y) : 0 < splitRadius r y := by
  have a := sites_pos r
  unfold splitRadius
  positivity

theorem radius_sq (r : FixedRegulator) (y : ℝ) :
    (splitRadius r y)^2 = scaleD r (y/2) y := by
  rw [splitRadius,div_pow,mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6),half_scale]
  ring

theorem radius_budget (r : FixedRegulator) (y : ℝ) {L d : ℝ} (hp : 0 < L) (hd : d ≤ L^2) :
    (splitRadius r y / L)^2 * d ≤ scaleD r (y/2) y := by
  rw [← radius_sq,div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left hd (sq_nonneg _)

theorem radius_cost (r : FixedRegulator) (y e L : ℝ) :
    e / (2*(splitRadius r y / L)) =
    L*e / (Real.sqrt 6 * (r.geometry.n:ℝ)^2*y) := by
  rw [← mul_div_assoc,div_div_eq_mul_div,splitRadius,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  ring

#print axioms XuGap.SeaIsotropy.splitRadius
#print axioms XuGap.SeaIsotropy.radius_pos
#print axioms XuGap.SeaIsotropy.radius_sq
#print axioms XuGap.SeaIsotropy.radius_budget
#print axioms XuGap.SeaIsotropy.radius_cost

end XuGap.SeaIsotropy
