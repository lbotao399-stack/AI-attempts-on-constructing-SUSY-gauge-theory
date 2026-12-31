import ChargeLimit.ChamberMean
import ChargeLimit.AggregateLimit

/-! Countably many regulator and absolute sector-mean tests characterize
the full signed limits. The sector functions need be continuous linear
only on each fixed compact part of each strict chamber, almost surely. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology SchwartzMap
namespace ChargeLimit.Ordered

def averageData {S : Type} [MeasurableSpace S] (P : Measure S) (D : S → Data) : Data where
  get l f := ∫ s, (D s).get l f ∂P

structure CountedSigned (L : Regulators) {S : Type} [MeasurableSpace S]
    (P : Measure S) (D : S → Data) : Prop extends L.Scaling where
  probability : IsProbabilityMeasure P
  bounds : L.SampleBounds
  absolute : ∀ {k} (l : Fin k → Paper.Field) n,
    OnSamples P (fun s (f : localTests k n) => (D s).get l f.val)
  limit : ∀ {k} (l : Fin k → Paper.Field) n i,
    Tendsto (L.correlation l (sampleAt k n i).val) atTop
      (𝓝 ((averageData P D).get l (sampleAt k n i).val))

variable {S : Type} [MeasurableSpace S] {P : Measure S} {D : S → Data} {L : Regulators}

theorem CountedSigned.converges (h : CountedSigned L P D) : L.Converges := by
  apply L.counted_iff.mp
  refine ⟨h.toScaling,h.bounds,?_⟩
  rintro ⟨k,l,n,i⟩
  exact (h.limit l n i).cauchySeq

variable (hs : ∀ᵐ s ∂P, LocalLinear (D s))
include hs

lemma local_family {k : ℕ} (l : Fin k → Paper.Field) (n : ℕ) :
    LocalFamily P (fun s (f : localTests k n) => (D s).get l f.val) :=
  hs.mono fun _ h => h l n

theorem SignedLimits.counted (h : SignedLimits L P D) : CountedSigned L P D := by
  refine ⟨h.converges.scaling,h.probability,L.bounds_iff.mp h.converges.bounded,?_,?_⟩
  · intro k l n
    exact (local_family hs l n).samples_iff.mpr fun f => (h.limits l _ (local_order f)).1
  intro k l n i
  exact (h.limits l _ (local_order (sampleAt k n i))).2

theorem CountedSigned.identify (h : CountedSigned L P D) :
    ∀ k, Agrees L.table (averageData P D) k := by
  have ha : LocalLinear (averageData P D) :=
    fun {_} l n => (local_family hs l n).mean (h.absolute l n)
  exact fun _ => agree_samples h.converges.localLinear ha fun l n i =>
    tendsto_nhds_unique (h.converges.limit _ _ (local_order (sampleAt _ n i))) (h.limit l n i)

theorem CountedSigned.signed (h : CountedSigned L P D) : SignedLimits L P D := by
  refine ⟨h.cutoff,h.positive,h.spacing,h.period,h.coupling,h.parity,h.probability,?_⟩
  intro k l f hf
  obtain ⟨n,hn⟩ := order_iff_local.mp hf
  refine ⟨(local_family hs l n).samples_iff.mp (h.absolute l n) ⟨f,hn⟩,?_⟩
  have ht := h.converges.limit l f hf
  rw [h.identify hs k l f hf] at ht
  exact ht

theorem counted_signed_iff : CountedSigned L P D ↔ SignedLimits L P D :=
  ⟨fun h => h.signed hs,fun h => h.counted hs⟩

end ChargeLimit.Ordered
