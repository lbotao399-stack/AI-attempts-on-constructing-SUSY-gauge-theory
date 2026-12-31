import SeaRatio.Sandwich

/-! Pass the unnormalized inequalities to the actual zero-mass reading on each Borel set. -/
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
variable (r : FixedRegulator) {t x y : ℝ}

theorem at_zero : readings r 0 = endpoint r := by simp [readings]

theorem at_grid (j : ℕ) : readings r (grid j) = law (stage r j) := by
  rw [readings,dif_pos ⟨grid_pos j,grid_le j⟩]
  rfl

theorem reading_tendsto {E : Set ℝ} (he : MeasurableSet E) :
    Tendsto (fun j => (readings r (grid j)).real E) atTop (𝓝 ((readings r 0).real E)) := by
  simp only [at_grid,at_zero]
  exact event_limit r he

theorem volume_limit :
    Tendsto (fun j => SeaZero.volume r (grid j)) atTop (𝓝 (SeaZero.volume r 0)) :=
  ((volume_continuous r).tendsto 0).comp grid_limit

theorem volume_order (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) :
    SeaZero.volume r x ≤ SeaZero.volume r y := by
  rcases hx.eq_or_lt with e|e
  · subst x
    rcases h.eq_or_lt with e|e
    · rw [e]
    apply le_of_tendsto (volume_limit r)
    filter_upwards [grid_limit.eventually (gt_mem_nhds e)] with j hj
    exact increasing_volume r (grid_pos j) (le_of_lt hj) hy
  exact increasing_volume r e h hy

theorem unnormalized (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1)
    {E : Set ℝ} (he : MeasurableSet E) :
    0 ≤ SeaZero.volume r y * (readings r y).real E - SeaZero.volume r x * (readings r x).real E ∧
    SeaZero.volume r y * (readings r y).real E - SeaZero.volume r x * (readings r x).real E ≤
      (SeaZero.volume r y - SeaZero.volume r x) * ceiling := by
  rcases hx.eq_or_lt with e|e
  · subst x
    rcases h.eq_or_lt with e|e
    · subst y; simp
    have f := tendsto_const_nhds (x := SeaZero.volume r y * (readings r y).real E)
      |>.sub ((volume_limit r).mul (reading_tendsto r he))
    have g := (tendsto_const_nhds (x := SeaZero.volume r y) |>.sub (volume_limit r)).mul_const ceiling
    refine ⟨ge_of_tendsto f ?_,le_of_tendsto_of_tendsto f g ?_⟩
    · filter_upwards [grid_limit.eventually (gt_mem_nhds e)] with j hj
      exact (integrated_gain r (grid_pos j) (le_of_lt hj) hy he).1
    · filter_upwards [grid_limit.eventually (gt_mem_nhds e)] with j hj
      exact (integrated_gain r (grid_pos j) (le_of_lt hj) hy he).2
  exact integrated_gain r e h hy he

#print axioms XuGap.SeaRatio.at_zero
#print axioms XuGap.SeaRatio.at_grid
#print axioms XuGap.SeaRatio.reading_tendsto
#print axioms XuGap.SeaRatio.volume_limit
#print axioms XuGap.SeaRatio.volume_order
#print axioms XuGap.SeaRatio.unnormalized

end XuGap.SeaRatio
