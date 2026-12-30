import SeaRecords.Nonnegative
import SeaRecords.Recorder

/-! Finite partitions of the physical record. The price approaches the full variation precisely when the record resolves the phase almost everywhere. -/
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
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
variable {f w v : Family s}
variable {A B C : ℝ}
open MeasurableSpace
variable {Y : Type*} [mY : MeasurableSpace Y] [CountablyGenerated Y]
variable {R : Field s × ℝ → Y}

include hs in
theorem record_limit (hf : Controlled s f A) (hw : Controlled s w B) (hr : Measurable R) :
    Monotone (finite_read s f w R) ∧
      Tendsto (finite_read s f w R) atTop
        (𝓝 (best s f w (MeasurableSpace.comap R mY))) := by
  have e : finite_read s f w R = fun n => best s f w (bins hr n) :=
    funext (finite_is_best hs hf hw hr)
  rw [e]
  exact ⟨fun i j hij => best_mono hs hf hw ((bins hr).le j) ((bins hr).mono hij),
    bins_limit hs hf hw hr⟩

include hs in
theorem record_criterion (hf : Controlled s f A) (hw : Controlled s w B) (hr : Measurable R) :
    Tendsto (finite_read s f w R) atTop (𝓝 (readTV s f w)) ↔
      direction s f w =ᵐ[variation s f w]
        mean (variation s f w) (MeasurableSpace.comap R mY) (direction s f w) := by
  rw [← no_loss hs hf hw hr.comap_le]
  have h := (record_limit hs hf hw hr).2
  exact ⟨fun h' => tendsto_nhds_unique h h',fun e => e ▸ h⟩

include hs in
theorem all_information (hf : Controlled s f A) (hw : Controlled s w B) :
    Tendsto (finite_read s f w id) atTop (𝓝 (readTV s f w)) := by
  have h := (record_limit hs hf hw (measurable_id : Measurable (id : Field s × ℝ → _))).2
  rw [MeasurableSpace.comap_id] at h
  have e : best s f w (full s) = readTV s f w := by
    haveI := finite hs hf hw
    rw [best,full,visible_full le_rfl (direction_int hs hf hw) (direction_norm s f w)
      (direction_meas hs hf.meas hw.meas),real_mass hs hf hw]
  rw [← e]
  exact h

include hs in
theorem spin_all_bins (hf : Controlled s f A) {σ : ℝ} (hc : Chiral s f σ)
    (hr : Measurable R) (n : ℕ) :
    finite_read s f (spinFamily s f) R n = budget s f := by
  rw [finite_is_best hs hf (spin_control hf) hr,spin_best hs hf hc ((bins hr).le n)]

include hs in
theorem pair_all_bins (hf : Controlled s f A) (hr : Measurable R) (n : ℕ) :
    budget s f ≤ finite_read s f (pairedFamily s f) R n := by
  rw [finite_is_best hs hf (paired_control hf) hr]
  exact price_floor hs hf ((bins hr).le n)

#print axioms XuGap.SeaRecords.record_limit
#print axioms XuGap.SeaRecords.record_criterion
#print axioms XuGap.SeaRecords.all_information
#print axioms XuGap.SeaRecords.spin_all_bins
#print axioms XuGap.SeaRecords.pair_all_bins

end XuGap.SeaRecords
