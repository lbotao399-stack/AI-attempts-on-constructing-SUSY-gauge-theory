import SeaFrames.OneBit

/-! Every finite approximation of the unoriented phase is blind. Counts use the original generators and the same marked variation in both limits. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFrames

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry SeaWidths
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
variable {f w v : Family s}
variable {A B C : ℝ}
variable {i j t : Label s.reference.geometry.n}
variable {Y : Type*} [mY : MeasurableSpace Y] {R : Field s × ℝ → Y}

include hs in
theorem zero_bins [MeasurableSpace.CountablyGenerated Y]
    (hf : Controlled s f A) (hw : Controlled s w B) (hr : Measurable R)
    (h : best s f w (MeasurableSpace.comap R mY) = 0) (k : ℕ) :
    finite_read s f w R k = 0 := by
  rw [finite_is_best hs hf hw hr]
  refine le_antisymm ?_ (best_nonneg ..)
  rw [← h]
  apply best_mono hs hf hw hr.comap_le
  rw [← join_bins hr]
  exact le_iSup (fun n => bins hr n) k

include hs in
theorem bit_limit (hf : Controlled s f A) (hw : Controlled s w B)
    (hne : i ≠ j) (fi : Rooted i f) (wj : Rooted j w) :
    (∀ k, finite_read s f (pairedFamily s w) (unoriented s f (pairedFamily s w)) k = 0) ∧
    Tendsto (finite_read s f (pairedFamily s w) (tagged s f (pairedFamily s w))) atTop
      (𝓝 (readTV s f (pairedFamily s w))) := by
  have hc := paired_control hw
  refine ⟨zero_bins hs hf hc (unoriented_meas hs hf.meas hc.meas) (unseen hs hf hw hne fi wj), ?_⟩
  rw [← seen hs hf hc]
  exact (record_limit hs hf hc (tagged_meas hs hf.meas hc.meas)).2

#print axioms XuGap.SeaFrames.zero_bins
#print axioms XuGap.SeaFrames.bit_limit

end XuGap.SeaFrames
