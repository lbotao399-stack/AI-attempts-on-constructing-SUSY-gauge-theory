import ChargeLimit.RawCluster

/-! From the two aggregate short-distance estimates to the target.
The known-sector version tests the mean of the Ward statistic. The
common-fit version tests only the original signed table, after its
decomposition and the Wightman tests have been supplied. -/
noncomputable section
open Paper Filter MeasureTheory
namespace ChargeLimit.Ordered
open Physical GNS Cells
variable (B : TestFamily) {S : Type} [MeasurableSpace S] {P : Measure S}
    {D : S → Data} {L : Regulators} {T : S → QuantumTheory}
    {f : Test} {b : ℝ}

theorem SignedLimits.running_of_pair (h : SignedLimits L P D)
    (hw : ∀ᵐ s ∂P, WightmanData (D s))
    (hm : MeanAt P (fun s => (D s).moment) L.table.compactNumber 4)
    (hf : HasCompactSupport (⇑f)) (hi : (∫ x, f x) ≠ 0) (hb : b < 8)
    (hp : PairEstimates L.table f b) : ∀ᵐ s ∂P, RunningData (D s) := by
  haveI := h.probability
  have hc := hp.cluster (hw.mono fun _ hs => hs.numbers.state) hm hf
  filter_upwards [hw,hc.samples hw hm hf] with s W he
  exact W.of_log hi hb he

theorem SignedLimits.construct_pair (h : SignedLimits L P D)
    (hw : ∀ᵐ s ∂P, WightmanData (D s))
    (hm : MeanAt P (fun s => (D s).moment) L.table.compactNumber 4)
    (hf : HasCompactSupport (⇑f)) (hi : (∫ x, f x) ≠ 0) (hb : b < 8)
    (hp : PairEstimates L.table f b) (hz : (∫ s, dataScore B (D s) ∂P) = 0) :
    Paper.SuperYangMills :=
  h.running_construct B (h.running_of_pair hw hm hf hi hb hp) hz

theorem SignedLimits.common_pair (h : SignedLimits L P D)
    (hw : ∀ᵐ s ∂P, IsWightman (T s)) (hm : Matches P D T) (hc : Controlled P T 6)
    (hf : HasCompactSupport (⇑f)) (hi : (∫ x, f x) ≠ 0) (hb : b < 8)
    (hp : PairEstimates L.table f b) (hz : Passes B (measurements B L.table)) :
    Paper.SuperYangMills := by
  have he : ∀ᵐ s ∂P, WightmanData (D s) := by
    filter_upwards [hw,hm] with s W ha
    exact numbers_of_sector W ha
  have hu : Controlled P T 4 := fun {_} hk => hc (hk.trans (by decide))
  have hv := h.running_of_pair he (h.meanAt hw hm hu) hf hi hb hp
  exact h.common_two B hw hm (hv.mono fun _ => And.right) hc hz

theorem SignedLimits.finite_pair [Finite S] (h : SignedLimits L P D)
    (hw : ∀ᵐ s ∂P, WightmanData (D s))
    (hf : HasCompactSupport (⇑f)) (hi : (∫ x, f x) ≠ 0) (hb : b < 8)
    (hp : PairEstimates L.table f b) (hz : Passes B (measurements B L.table)) :
    Paper.SuperYangMills := by
  haveI := h.probability
  obtain ⟨R,hr,hm⟩ := h.models hw
  exact h.common_pair B hr hm ((FiniteSectors.of_finite P R).controlled hr 6) hf hi hb hp hz

theorem SignedLimits.finite_tile [Finite S] (h : SignedLimits L P D)
    (hw : ∀ᵐ s ∂P, WightmanData (D s)) (hp : PairEstimates L.table (tile standard) 2)
    (hz : Passes B (measurements B L.table)) : Paper.SuperYangMills :=
  h.finite_pair B hw (tile_compact standard) (by rw [tile_integral]; exact one_ne_zero)
    (by norm_num) hp hz

end ChargeLimit.Ordered
