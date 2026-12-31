import ChargeLimit.SeparatedSD
import ChargeLimit.AggregateConstruction

/-! Construction using only the two separated even probes to test
short distances on the unseparated table. In the finite rank version
the vacuum law is also built from this table. -/
noncomputable section
open Paper MeasureTheory Filter
namespace ChargeLimit.Ordered
open Physical Tubes GNS
variable (B : TestFamily) {S : Type} [MeasurableSpace S] {P : Measure S}
  {D : S → Data} {L : Regulators} {k : ℕ} {g : Test} {b : ℝ}

theorem SignedLimits.running_euclidean (h : SignedLimits L P D)
    (hw : ∀ᵐ s ∂P, WightmanData (D s)) (hg : Before g) (hi : (∫ x, g x) ≠ 0) (hb : b < 8)
    (he : EuclideanEstimates L.table g b) : ∀ᵐ s ∂P, RunningData (D s) := by
  filter_upwards [hw,h.estimate_sample hw hg he] with s W hs
  exact W.of_log (hg.integral_boundary.symm ▸ hi) hb hs

theorem SignedLimits.construct_euclidean (h : SignedLimits L P D)
    (hw : ∀ᵐ s ∂P, WightmanData (D s)) (hg : Before g) (hi : (∫ x, g x) ≠ 0)
    (he : EuclideanEstimates L.table g 2) (hz : (∫ s, dataScore B (D s) ∂P) = 0) :
    Paper.SuperYangMills :=
  h.running_construct B (h.running_euclidean hw hg hi (by norm_num) he) hz

theorem AggregateLimit.euclidean (h : AggregateLimit L k)
    (hg : Before g) (hi : (∫ x, g x) ≠ 0) (hb : b < 8)
    (he : EuclideanEstimates L.table g b)
    (hz : Passes B (measurements B L.table)) : Paper.SuperYangMills := by
  obtain ⟨A⟩ := h.spectral.split h.rank
  have hs := h.signed A
  exact hs.finite_two B (hs.running_euclidean (Eventually.of_forall A.table) hg hi hb he) hz

/-- The scale exponents, label order, time reflection, and order of
the two limits are those of the even pair in the step 22 note. -/
theorem separated_construction (h : AggregateLimit L k)
    (hg : Before g) (hi : (∫ x, g x) ≠ 0) (he : SeparatedSD L.table g)
    (hz : Passes B (measurements B L.table)) : Paper.SuperYangMills :=
  h.euclidean B hg hi (by norm_num) (he.estimates hg.compact) hz

end ChargeLimit.Ordered
