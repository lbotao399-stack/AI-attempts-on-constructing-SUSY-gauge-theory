import SeaDisk.Quadratics

/-! Positivity holds before integration, even at a massless zero or a configuration of zero gauge weight. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory Polynomial
open XuGap.OriginalMeasure XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open ThermalWords BoundaryWords
open XuGap.ActualU2GaugeMass XuGap.ActualU1SignScalarU01
open LatticeGap hiding Good
open LatticeDag.Compact LatticeDag.Exchange
variable {n : ℕ} [NeZero n] {U : Config n} {β m t r : ℝ}
variable {z : ℂ} {k d : ℕ} {A B : Op n}
open scoped ComplexOrder
variable {x : ℝ}

theorem density_bright (he : Even n) (β : ℝ) (U : Config n) : Bright (density β U) := by
  by_cases h : gaugeDensity β U = 0
  · have a : density β U = 0 := by
      apply Polynomial.funext
      intro z
      simp [density_value,h]
    intro j
    simp [a]
  apply bright_axis (density_mirror he h) (density_axis he h)
  rw [← Complex.ofReal_one,density_value,bare_real,← sea_val he zero_lt_one le_rfl]
  exact pos_real (sea_pos β 1 U)

#print axioms SeaDisk.density_bright

end SeaDisk
end
