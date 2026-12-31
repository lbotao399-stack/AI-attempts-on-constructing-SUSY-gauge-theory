import ChargeLimit.DefectMean

/-! The sector average of the bounded defect is an exact replacement
for the entire supercharge clause in the target. No common coefficient
and no uniform control of analytic continuation over the mixture. -/
noncomputable section
open Paper Filter MeasureTheory
namespace ChargeLimit.Ordered
open Physical

variable {S : Type} [MeasurableSpace S] {P : Measure S} {T : S → QuantumTheory}
  {L : Regulators} (B : TestFamily)

theorem Regulators.Realizes.measurable (h : L.Realizes P T) : OrderedMeasurable P T :=
  fun {_} _ l f hf => (h.limits l f hf).1.aestronglyMeasurable

theorem Regulators.Realizes.restrict (h : L.Realizes P T) :
    L.Realizes P (fun s => core (T s)) := by
  refine ⟨h.cutoff,h.positive,h.spacing,h.period,h.coupling,h.parity,h.probability,?_,?_⟩
  · filter_upwards [h.sectors] with s hs
    rw [core,dif_pos hs.1]
    exact ⟨CoreDomain.wightman _ hs.1,CoreDomain.interacting _ hs.2⟩
  · intro k l f hf
    simp only [core_correlations]
    exact h.limits l f hf

def Construction : Prop :=
  ∃ (L : Regulators) (S : Type) (_ : MeasurableSpace S) (P : Measure S) (T : S → QuantumTheory),
    L.Realizes P T ∧ (∫ s, statistic B (T s) ∂P) = 0

theorem criterion : Paper.SuperYangMills ↔ Construction B := by
  rw [sector_construction_iff B]
  constructor
  · rintro ⟨c,N,a,β,Z,S,m,P,T,hc,ha,h₀,hN,hβ,hZ,hP,hs,hl⟩
    let L : Regulators := ⟨c,N,a,β,Z⟩
    have hw : L.Realizes P T :=
      ⟨hc,ha,h₀,hN,hβ,hZ,hP,hs.mono fun _ h => ⟨h.1,h.2.1⟩,hl⟩
    haveI := hP
    exact ⟨L,S,m,P,T,hw,(statistic_mean B hw.sectors hw.measurable).mpr hs⟩
  · rintro ⟨L,S,m,P,T,h,he⟩
    haveI := h.probability
    exact ⟨L.c,L.N,L.a,L.β,L.Z,S,m,P,T,h.cutoff,h.positive,h.spacing,h.period,h.coupling,h.parity,
      h.probability,(statistic_mean B h.sectors h.measurable).mp he,h.limits⟩

end ChargeLimit.Ordered
