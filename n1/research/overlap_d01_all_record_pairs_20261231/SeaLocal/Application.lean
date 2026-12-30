import SeaLocal.Rescale

/-! Physical-scale bounds. The only budget supplied here is a hypothesis at the specified outer mass. -/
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

theorem fixed_period_weight :
    fullWeight r j k x (probeMass r τ/2) / SeaZero.volume r 0 ≤
    2 * prefactor K w τ / (3*(periodOf r)^4) := by
  rw [← rescale_weight]
  exact half_weight r j k (probe_pos r τ) hu hb hx h

theorem fixed_period_change :
    fullChange r j k x (probeMass r τ/2) / SeaZero.volume r 0 ≤
    prefactor K w τ * Real.exp (-τ) / (2*(periodOf r)^2) := by
  rw [← rescale_change]
  exact half_change r j k (probe_pos r τ) hu hb hx h

theorem fixed_period_window {d : ℝ} (hd : d^2 < 1)
    {q : Spectator (bare r)} (hq : restricted r d q) :
    ‖original r j k x q‖ ≤ reach (probeMass r τ/2) d *
      (2 * prefactor K w τ / (3*(periodOf r)^4)) := by
  rw [← rescale_weight]
  exact low_test r j k (probe_pos r τ) hu hb hx h hd hq

theorem fixed_period_own {q : Spectator (bare r)} (hq : Measurable q)
    (bq : ∀ z, ‖q z‖ ≤ 1) :
    ‖normalized r j k (probeMass r τ/2) q - normalized r j k x q‖ ≤
      prefactor K w τ * Real.exp (-τ) / (2*(periodOf r)^2) +
      costAt K w τ * Real.sqrt (2 * prefactor K w τ / (3*(periodOf r)^4)) := by
  rw [← rescale_weight,← rescale_change]
  exact own_change r j k (probe_pos r τ) hu hb hx h hq bq

#print axioms XuGap.SeaLocal.fixed_period_weight
#print axioms XuGap.SeaLocal.fixed_period_change
#print axioms XuGap.SeaLocal.fixed_period_window
#print axioms XuGap.SeaLocal.fixed_period_own

end XuGap.SeaLocal
