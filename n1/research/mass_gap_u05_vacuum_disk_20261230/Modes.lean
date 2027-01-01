import SeaDisk.IndicatorBound
import SeaDisk.PressureSlope
import SeaDisk.Oriented

/-! Resolve twice the logarithmic mass derivative, multiplied by the density, into one nonnegative polynomial per spectral mode. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped Matrix BigOperators ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open BoundaryWords ThermalWords PairedWords TwistedVacuum
variable {n : ℕ} [NeZero n] {i j : ℕ} {T R : Obs n}
variable {f g : Slot n → ℂ} {w : List (Slot n)} {k l r : ℕ}
open Polynomial Finset
variable {U : Config n} {z : ℂ} {β : ℝ}
open MeasureTheory XuGap.OriginalMeasure
open scoped ComplexOrder
variable {tr : Trajectory} {a m t u v : ℝ} {d b N : ℕ} {M : ℕ → ℝ}
open XuGap.ActualU2GaugeMass

theorem indicators (he : Even n) (h : gaugeDensity β U ≠ 0) :
    ∃ F : Slot n → ℂ[X], ∀ i, Indicator (eigenSquare U i) (density β U) (F i) := by
  apply Classical.axiomOfChoice
  intro i
  have g : 0 ≤ (density β U).eval 1 := by
    rw [← Complex.ofReal_one,density_value,bare_real,← sea_val he zero_lt_one le_rfl]
    exact pos_real (sea_pos β 1 U)
  apply indicator_exists (eigen_window h i) _ (density_mirror he h) (density_axis he h) g
  rw [density_fourth he h,fourthLine]
  exact dvd_mul_of_dvd_right (dvd_prod_of_mem _ (mem_univ i)) _

theorem resolve_modes (he : Even n) (h : gaugeDensity β U ≠ 0) {F : Slot n → ℂ[X]}
    (g : ∀ i, Indicator (eigenSquare U i) (density β U) (F i)) :
    (∑ i, F i) = C 2 * (X * derivative (density β U)) := by
  apply mass_segment_ext
  intro m p b
  rw [eval_finset_sum,eval_mul,eval_C,eval_mul,eval_X,← mul_assoc,pressure_point he p b,
    pressureDensity,mass_spectrum h p b,Complex.ofReal_mul,Complex.ofReal_sum,
    mul_comm (seaDensity β m U:ℂ),sum_mul]
  apply sum_congr rfl
  intro i _
  rw [(g i).value (eigen_window h i) p,density_value,bare_real,← sea_val he p b]

#print axioms SeaDisk.indicators
#print axioms SeaDisk.resolve_modes

end SeaDisk
end
