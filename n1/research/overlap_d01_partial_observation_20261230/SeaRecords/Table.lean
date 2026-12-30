import SeaRecords.Groups

/-! The price of a finite report is the sum of the absolute cell charges after integration. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRecords

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry SeaWidths
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator
variable {X : Type*} {m m₀ : MeasurableSpace X} {μ : @Measure X m₀}
variable {q z : X → ℂ}
variable {Y : Type*} [Fintype Y] {r : X → Y}

def cell_price (μ : @Measure X m₀) (z : X → ℂ) (r : X → Y) :=
  ∑ i, ‖cell μ z r i‖

theorem cell_table (hr : information r ≤ m₀) (hz : Integrable z μ) :
    (∫ x, phase (cell μ z r (r x)) * z x ∂μ) = (cell_price μ z r : ℂ) := by
  rw [regroup hr hz (fun i => phase (cell μ z r i))]
  simp only [phase_read,cell_price,Complex.ofReal_sum]

theorem finite_optimum [IsFiniteMeasure μ] (hr : information r ≤ m₀) (hz : Integrable z μ) :
    visible μ (information r) z = cell_price μ z r := by
  apply le_antisymm
  · have e := attain hr hz
    obtain ⟨a,ha,ea⟩ := as_table (phase_meas μ (information r) z)
      (fun x => (phase_unit μ (information r) z x).le)
    rw [ea,regroup hr hz a] at e
    calc
      _ = ‖∑ i, a i * cell μ z r i‖ := by
        rw [e,Complex.norm_real,Real.norm_of_nonneg (visible_nonneg _ _ _)]
      _ ≤ ∑ i, ‖a i * cell μ z r i‖ := norm_sum_le _ _
      _ ≤ _ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (ha i)
  · have e := upper hr hz (by_record r (fun i => phase (cell μ z r i)))
      (fun x => (phase_norm _).le)
    rw [cell_table hr hz,Complex.norm_real,Real.norm_of_nonneg
      (show 0 ≤ cell_price μ z r from Finset.sum_nonneg fun _ _ => norm_nonneg _)] at e
    exact e

#print axioms XuGap.SeaRecords.cell_price
#print axioms XuGap.SeaRecords.cell_table
#print axioms XuGap.SeaRecords.finite_optimum

end XuGap.SeaRecords
