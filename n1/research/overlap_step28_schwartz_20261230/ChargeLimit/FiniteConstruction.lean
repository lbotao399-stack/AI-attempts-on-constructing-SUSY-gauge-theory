import ChargeLimit.FiniteSpectrum
import ChargeLimit.PairConstruction

/-! A single aggregate table for the energy, short-distance and
common Ward tests. The signed limit decomposition and the basic
reconstruction tests on its components remain explicit inputs. -/
noncomputable section
open Paper Filter MeasureTheory
namespace ChargeLimit.Ordered.SignedLimits
open Physical Cells GNS
variable (B : TestFamily) {S : Type} [MeasurableSpace S] {P : Measure S}
    {D : S → Data} {L : Regulators} {f : Test} {b : ℝ}
    (h : SignedLimits L P D) (hf : FiniteTables P D)
    (hs : ∀ᵐ s ∂P, BasicData (D s)) (he : EnergyNumbers (entry L.table.moment))
include h hf hs he

theorem finite_average (hc : HasCompactSupport (⇑f)) (hi : (∫ x, f x) ≠ 0)
    (hb : b < 8) (hp : PairEstimates L.table f b)
    (hz : (∫ s, dataScore B (D s) ∂P) = 0) : Paper.SuperYangMills := by
  haveI := h.probability
  have hw := (h.finite_energy_iff hf hs).mp he
  obtain ⟨R,hr,hm,hu⟩ := h.finite_models hf hw
  exact h.construct_pair B hw (h.meanAt hr hm (hu.controlled hr 4)) hc hi hb hp hz

theorem finite_common (hc : HasCompactSupport (⇑f)) (hi : (∫ x, f x) ≠ 0)
    (hb : b < 8) (hp : PairEstimates L.table f b)
    (hz : Passes B (measurements B L.table)) : Paper.SuperYangMills := by
  haveI := h.probability
  have hw := (h.finite_energy_iff hf hs).mp he
  obtain ⟨R,hr,hm,hu⟩ := h.finite_models hf hw
  exact h.common_pair B hr hm (hu.controlled hr 6) hc hi hb hp hz

theorem finite_construction (hp : PairEstimates L.table (tile standard) 2)
    (hz : Passes B (measurements B L.table)) : Paper.SuperYangMills :=
  h.finite_common B hf hs he (tile_compact standard) (by rw [tile_integral]; exact one_ne_zero)
    (by norm_num) hp hz

end ChargeLimit.Ordered.SignedLimits
