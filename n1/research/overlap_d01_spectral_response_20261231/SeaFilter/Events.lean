import SeaFilter.Domination

/-! The common functional takes nonnegative real values on every height event. Measurability is needed only for the integrated reading. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFilter

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)

def select (W : Set ℝ) : ℝ → ℂ := W.indicator (fun _ => 1)

def weightOf (s : ActualU1ResidualStage) (W : Set ℝ) : ℝ := (common s (select W)).re

theorem select_meas {W : Set ℝ} (hW : MeasurableSet W) : Measurable (select W) :=
  measurable_const.indicator hW

theorem select_bdd (W : Set ℝ) (c : ℝ) : ‖select W c‖ ≤ 1 := by
  simp only [select,Set.indicator]
  split <;> simp

theorem read_window (U : Field s) (W : Set ℝ) :
    gathered s (select W) U = ((sea s U * inside U s.mass W : ℝ) : ℂ) := by
  rw [gathered,inside,inWindow,Finset.sum_filter,Complex.ofReal_mul,Complex.ofReal_sum]
  apply congrArg ((sea s U : ℂ) * ·)
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : c ∈ W <;> simp [select,h]

variable {W : Set ℝ} (hW : MeasurableSet W)
include hs hW

theorem event_mass :
    (∫ U, sea s U * inside U s.mass W ∂links s) = scale s * weightOf s W := by
  have e := integrated_real hs (select_meas hW) (select_bdd W)
  simp only [read_window,Complex.ofReal_re] at e
  exact e

theorem event_real : common s (select W) = (weightOf s W : ℂ) := by
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (scale_pos hs).ne')
  rw [← integrated hs (select_meas hW) (select_bdd W),← Complex.ofReal_mul,← event_mass hs hW]
  simp_rw [read_window]
  exact integral_complex_ofReal

theorem weight_nonneg : 0 ≤ weightOf s W := by
  refine (norm_nonneg _).trans
    (dominate hs (select_meas hW) (select_bdd W) (select_meas hW) (select_bdd W) ?_)
  intro c _
  by_cases h : c ∈ W <;> simp [select,h]

theorem simple_price : ‖common s (select W)‖ = weightOf s W := by
  rw [event_real hs hW,Complex.norm_real,Real.norm_of_nonneg (weight_nonneg hs hW)]

#print axioms XuGap.SeaFilter.select
#print axioms XuGap.SeaFilter.weightOf
#print axioms XuGap.SeaFilter.select_meas
#print axioms XuGap.SeaFilter.select_bdd
#print axioms XuGap.SeaFilter.read_window
#print axioms XuGap.SeaFilter.event_mass
#print axioms XuGap.SeaFilter.event_real
#print axioms XuGap.SeaFilter.weight_nonneg
#print axioms XuGap.SeaFilter.simple_price

end XuGap.SeaFilter
