import SeaLocal.Application

/-! Quantitative bounds in a fixed physical box. Both labels may depend on the cutoff. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaLocal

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
variable (r : FixedRegulator) (j k : Slot r.geometry.n)
variable {τ K w x : ℝ} (hu : probeMass r τ ≤ 1)
    (hb : Budget r (probeMass r τ) (costAt K w τ))
    (hx : 0 ≤ x) (h : x ≤ probeMass r τ / 2)

include hu hb hx h

theorem exponential_change (hK : 0 ≤ K) (hw : w ≤ Real.exp (-2*τ)) :
    fullChange r j k x (probeMass r τ/2) / SeaZero.volume r 0 ≤
      K * Real.exp (-τ) / (periodOf r)^2 := by
  apply (fixed_period_change r j k hu hb hx h).trans
  have d := period_pos r
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (prefactor_bound hK hw)
    (mul_nonneg (Real.exp_pos (-τ)).le (sq_nonneg (periodOf r)))]

theorem linear_window (hK : 0 ≤ K) (hw : w ≤ Real.exp (-2*τ))
    {d : ℝ} (hd : d^2 ≤ 1/2) {q : Spectator (bare r)} (hq : restricted r d q) :
    ‖original r j k x q‖ ≤ (2 * |d| + probeMass r τ/2) * (4*K/(3*(periodOf r)^4)) := by
  have b := probe_pos r τ
  have p := period_pos r
  have c := fixed_period_window r j k hu hb hx h (by linarith : d^2 < 1) hq
  apply c.trans
  have a : 2 * prefactor K w τ / (3 * (periodOf r)^4) ≤ 4*K/(3*(periodOf r)^4) :=
    div_le_div_of_nonneg_right (by linarith only [prefactor_bound hK hw]) (by positivity)
  exact (mul_le_mul_of_nonneg_left a (Real.sqrt_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (reach_linear (by positivity) hd) (by positivity))

#print axioms XuGap.SeaLocal.exponential_change
#print axioms XuGap.SeaLocal.linear_window

end XuGap.SeaLocal
