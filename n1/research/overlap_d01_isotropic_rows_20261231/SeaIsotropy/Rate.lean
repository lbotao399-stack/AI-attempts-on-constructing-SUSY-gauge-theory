import SeaIsotropy.Maximum

/-! Exponential gain at a fixed period after the scalar substitution. The support and the choice of rows can change with the cutoff. -/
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

variable (r : FixedRegulator) {τ K w : ℝ} (hK : 0 ≤ K) (hw : w ≤ Real.exp (-2*τ))

theorem sqrt_six : 2 ≤ Real.sqrt 6 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6),Real.sqrt_nonneg 6]

include hK hw in
theorem cash {L : ℝ} (hL : 0 < L) :
    L * costAt K w τ / (Real.sqrt 6 * (r.geometry.n:ℝ)^2 * probeMass r τ) ≤
      L * K * Real.exp (-τ) / (periodOf r)^2 := by
  have m := period_pos r
  have a := sites_pos r
  have d := probe_pos r τ
  rw [mul_div_assoc L,show L*K*Real.exp (-τ) / (periodOf r)^2 =
    L * (K*Real.exp (-τ)/(periodOf r)^2) by ring]
  apply mul_le_mul_of_nonneg_left _ hL.le
  rw [show Real.sqrt 6 * (r.geometry.n:ℝ)^2 * probeMass r τ =
    (Real.sqrt 6/2)*(2 * (r.geometry.n:ℝ)^2 * probeMass r τ) by ring,
    mul_comm (Real.sqrt 6/2),div_mul_eq_div_div,rescale_change]
  rw [div_le_iff₀ (by positivity),div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have p : prefactor K w τ ≤ K * Real.sqrt 6 :=
    (prefactor_bound hK hw).trans (by nlinarith [sqrt_six])
  linarith only [mul_le_mul_of_nonneg_right p
    (mul_nonneg (Real.exp_pos (-τ)).le (sq_nonneg (periodOf r)))]

#print axioms XuGap.SeaIsotropy.sqrt_six
#print axioms XuGap.SeaIsotropy.cash

end XuGap.SeaIsotropy
