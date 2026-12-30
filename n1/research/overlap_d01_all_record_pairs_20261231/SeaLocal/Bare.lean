import SeaLocal.Active

/-! The polynomial at zero is the original ordered word, including zero-vacuum configurations. -/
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
variable {x t y : ℝ} (ht : 0 < t) (hu : t ≤ 1)
variable (hx : 0 ≤ x) (h : x ≤ t)

theorem density_cont (r : FixedRegulator) (U : r.gaugeConfig) :
    Continuous (fun m => density r m U) := by
  simp only [SeaMoment.density_eq]
  exact Complex.continuous_re.comp (continuous_deg (weighted_degree r U))

include ht hu hx h

theorem weight_closed (U : r.gaugeConfig) :
    weightedTV r j k x t U ≤ both r j k t U := by
  rcases hx.eq_or_lt with e|e
  · subst x
    apply le_of_tendsto (((weighted_cont r j k t U).tendsto 0).comp grid_limit)
    filter_upwards [grid_limit.eventually (gt_mem_nhds ht)] with i hi
    exact field_weight r j k ht hu (grid_pos i) (le_of_lt hi) U
  exact field_weight r j k ht hu e h U

theorem change_closed {R : ℝ} (hr : 0 < R) (U : r.gaugeConfig) :
    differenceTV r j k x t U ≤ 1/(2*R) * (density r t U - density r x U) +
        R/2 * rowEnergy r t j U + (t-x) * both r j k t U := by
  rcases hx.eq_or_lt with e|e
  · subst x
    have a : Continuous (fun m => 1/(2*R) * (density r t U - density r m U) +
        R/2 * rowEnergy r t j U + (t-m) * both r j k t U) :=
      ((continuous_const.mul (continuous_const.sub (density_cont r U))).add continuous_const).add
        ((continuous_const.sub continuous_id).mul continuous_const)
    apply le_of_tendsto_of_tendsto (((difference_cont r j k t U).tendsto 0).comp grid_limit)
      ((a.tendsto 0).comp grid_limit)
    filter_upwards [grid_limit.eventually (gt_mem_nhds ht)] with i hi
    exact field_change r j k ht hu (grid_pos i) (le_of_lt hi) hr U
  exact field_change r j k ht hu e h hr U

#print axioms XuGap.SeaLocal.density_cont
#print axioms XuGap.SeaLocal.weight_closed
#print axioms XuGap.SeaLocal.change_closed

end XuGap.SeaLocal
