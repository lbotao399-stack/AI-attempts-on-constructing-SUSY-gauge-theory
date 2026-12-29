import D4Bridge.RegulatorRecord
import Mathlib.Topology.Metrizable.Urysohn

/-! A bounded common subsequence of row coordinates in the joint law returns to the physical coupling with all finite tail constraints intact. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {Ω : Type*} [MeasurableSpace Ω]
    (w : ℕ → ℕ → Ω → ℝ≥0∞) (mw : ∀ i k, Measurable (w i k))
variable (μ : Measure Ω) [IsFiniteMeasure μ] (C : ℝ≥0∞) (hC : C ≠ ∞)
    (cost : ∀ i, ∀ᶠ k in atTop, (∫⁻ x, w i k x ∂μ) ≤ C)

include mw hC cost in
theorem admissible_row_record :
    ∀ᵐ x ∂μ, ∃ z : RowSample, z.1 = regulatorRecord w x ∧ compatibleRows z ∧
      ∃ B : ℝ, 0 < B ∧ ∃ p : ℕ → ℕ, StrictMono p ∧
        ∀ i, z.2 (p i) < ENNReal.ofReal B := by
  have ma := sample_measurable w mw
  obtain ⟨L,hL,ν,t,lim⟩ := compact_regulator_law μ _ ma
  have frozen : (ν : Measure RowSample).map Prod.fst = μ.map (regulatorRecord w) :=
    frozen_coordinate ma lim continuous_fst (fun _ => rfl)
  have mass : (ν : Measure RowSample) univ = μ univ := by
    simpa only [Measure.map_apply measurable_fst MeasurableSet.univ,
      Measure.map_apply (record_measurable w mw) MeasurableSet.univ, preimage_univ]
      using congrArg (fun m : Measure RowRecord => m univ) frozen
  have ok : ∀ᵐ z ∂(ν : Measure RowSample), compatibleRows z := by
    refine ae_all_iff.mpr fun q => ?_
    apply closed_tail ma lim mass (C := {z | z.1 q ≤ q.1.sup z.2})
    · exact isClosed_le ((continuous_apply q).comp continuous_fst)
        ((finite_peak_continuous q.1).comp continuous_snd)
    exact (eventual_compatibility w q).filter_mono t
  let u (i : ℕ) (z : RowSample) := z.2 i
  have uc (i : ℕ) : Continuous (u i) := (continuous_apply i).comp continuous_snd
  have est (i : ℕ) : (∫⁻ z, u i z ∂(ν : Measure RowSample)) ≤ C :=
    compact_moment μ ma lim (uc i) ((cost i).filter_mono t)
  have many := bounded_subsequence_ae (ν : Measure RowSample) u
    (fun i => (uc i).measurable) C hC est
  exact lift_observation continuous_fst (record_measurable w mw) frozen (ok.and many)

#print axioms XuGap.NativeSchwartz.admissible_row_record
end XuGap.NativeSchwartz
