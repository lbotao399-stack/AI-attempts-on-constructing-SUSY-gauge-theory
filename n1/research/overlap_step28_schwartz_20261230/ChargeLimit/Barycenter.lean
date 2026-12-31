import ChargeLimit.MeasuredWords
import ChargeLimit.MeanWick
import ChargeLimit.AggregateLimit

/-! Interchange between probability means and ordered continuation.
In the backward direction the only extra requirement is absolute
integrability of each boundary word. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap
namespace ChargeLimit.Ordered
open GNS Physical
variable {S : Type} [MeasurableSpace S] {P : Measure S} {D : S → Data}
  {E : Data} {L : Regulators} {m : Word → ℂ}

def WordIntegrable (P : Measure S) (D : S → Data) : Prop :=
  ∀ w, Integrable (fun s => (D s).moment w) P

theorem signed_of_mean [IsProbabilityMeasure P] (hl : L.Converges)
    (hr : Regular L.table) (hs : ∀ᵐ s ∂P, WightmanData (D s))
    (hm : WordMean P (fun s => (D s).moment) L.table.moment) : SignedLimits L P D := by
  have hg := hm.spectral (hs.mono fun _ g => (moment_axioms g).toSpectralMoments)
  have he := (agrees_iff hr hg.table.1).mpr hg.table.2.symm
  refine ⟨hl.cutoff,hl.positive,hl.spacing,hl.period,hl.coupling,hl.parity,inferInstance,?_⟩
  intro k l f hf
  have hw := hm.ordered l hs hf
  exact ⟨hw.integrable,by rw [hw.mean,← he k l f hf]; exact hl.limit l f hf⟩

namespace SignedLimits
variable (h : SignedLimits L P D) (hs : ∀ᵐ s ∂P, WightmanData (D s))
include h hs

theorem barycenter (hm : WordMean P (fun s => (D s).moment) m) :
    Regular L.table ∧ L.table.moment = m := by
  haveI := h.probability
  have hg := hm.spectral (hs.mono fun _ g => (moment_axioms g).toSpectralMoments)
  have he : ∀ k, Agrees L.table (Tubes.euclidean m) k := by
    intro k l f hf
    exact (h.limits l f hf).2.limUnder_eq.trans (hm.ordered l hs hf).mean
  have hr := hg.table.1.congr he
  exact ⟨hr,((agrees_iff hr hg.table.1).mp he).trans hg.table.2⟩

theorem integrable_mean (hi : WordIntegrable P D) :
    Regular L.table ∧ WordMean P (fun s => (D s).moment) L.table.moment := by
  let m (w : Word) := ∫ s, (D s).moment w ∂P
  have hm : WordMean P (fun s => (D s).moment) m := fun w => ⟨hi w,rfl⟩
  obtain ⟨hr,he⟩ := h.barycenter hs hm
  exact ⟨hr,he.symm ▸ hm⟩

theorem bounded_mean (hb : WordBounds P (fun s => (D s).moment)) :
    Regular L.table ∧ WordMean P (fun s => (D s).moment) L.table.moment := by
  haveI := h.probability
  exact h.integrable_mean hs (MeasuredData.integrable (D:=D) h.measured hs hb)

end SignedLimits

theorem signed_mean_iff [IsProbabilityMeasure P] (hs : ∀ᵐ s ∂P, WightmanData (D s)) :
    SignedLimits L P D ∧ WordIntegrable P D ↔ L.Converges ∧ Regular L.table ∧
      WordMean P (fun s => (D s).moment) L.table.moment :=
  ⟨fun h => ⟨h.1.converges,h.1.integrable_mean hs h.2⟩,fun h =>
    ⟨signed_of_mean h.1 h.2.1 hs h.2.2,fun w => (h.2.2 w).integrable⟩⟩

end ChargeLimit.Ordered
