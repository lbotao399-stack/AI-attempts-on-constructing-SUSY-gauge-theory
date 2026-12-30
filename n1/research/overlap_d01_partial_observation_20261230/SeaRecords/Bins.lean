import SeaRecords.Refinement
import Mathlib.Probability.Process.PartitionFiltration

/-! Successive finite partitions of the reported variable and the information they recover. -/
noncomputable section
open MeasureTheory Topology
open Filter (Tendsto atTop)
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRecords

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry SeaWidths
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator
open MeasurableSpace ProbabilityTheory

variable {X Y : Type*} {m₀ : MeasurableSpace X} [mY : MeasurableSpace Y]
variable [CountablyGenerated Y] {r : X → Y}

def bins (hr : Measurable[m₀] r) : Filtration ℕ m₀ where
  seq n := MeasurableSpace.comap r (countableFiltration Y n)
  mono' _ _ h := MeasurableSpace.comap_mono ((countableFiltration Y).mono h)
  le' n := (MeasurableSpace.comap_mono ((countableFiltration Y).le n)).trans hr.comap_le

theorem join_bins (hr : Measurable[m₀] r) : (⨆ n, bins hr n) = MeasurableSpace.comap r mY := by
  change (⨆ n, MeasurableSpace.comap r (countableFiltration Y n)) = _
  rw [← comap_iSup,iSup_countableFiltration]

theorem finite_generator (hr : Measurable[m₀] r) (n : ℕ) :
    ∃ a : Set (Set X), a.Finite ∧ bins hr n = generateFrom a := by
  refine ⟨(fun t => r ⁻¹' t) '' countablePartition Y n,
    (finite_countablePartition Y n).image _,?_⟩
  change MeasurableSpace.comap r (generateFrom (countablePartition Y n)) = _
  rw [comap_generateFrom]

variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
variable {f w : Family s} {A B : ℝ}

include hs in
theorem bins_limit (hf : Controlled s f A) (hw : Controlled s w B)
    {R : Field s × ℝ → Y} (hR : Measurable R) :
    Tendsto (fun n => best s f w (bins hR n)) atTop (𝓝 (best s f w (MeasurableSpace.comap R mY))) := by
  have h := refining hs (bins hR) hf hw
  rwa [join_bins] at h

include hs in
theorem full_limit (hf : Controlled s f A) (hw : Controlled s w B) :
    Tendsto (fun n => best s f w (countableFiltration (Field s × ℝ) n)) atTop
      (𝓝 (readTV s f w)) := by
  apply exhausts hs (countableFiltration (Field s × ℝ)) hf hw
  rw [iSup_countableFiltration]
  exact direction_meas hs hf.meas hw.meas

#print axioms XuGap.SeaRecords.bins
#print axioms XuGap.SeaRecords.join_bins
#print axioms XuGap.SeaRecords.finite_generator
#print axioms XuGap.SeaRecords.bins_limit
#print axioms XuGap.SeaRecords.full_limit

end XuGap.SeaRecords
