import ChargeLimit.LatticeLinear

/-! All-order compactness for the literal signed correlations of
the target. One subsequence works for all orders, labels and test
functions, without choosing a positive dominating measure. -/
noncomputable section
open Paper Filter Set Metric
open scoped Topology
namespace ChargeLimit.Ordered
open Regulators

abbrev ReadIndex := Σ k : ℕ, (Fin k → Paper.Field) × ℕ × ℕ

instance : Countable ReadIndex := by unfold ReadIndex; infer_instance

namespace Regulators

variable (L : Regulators)

def reading (i : ReadIndex) (m : ℕ) : ℂ :=
  L.restrict i.2.1 i.2.2.1 m (sampleAt i.1 i.2.2.1 i.2.2.2)

/-- Every index here is countable. `SampleBounds` is a bound by
a finite sum of Schwartz seminorms on the fixed samples. -/
structure CountedLimit : Prop extends L.Scaling where
  bounds : L.SampleBounds
  cauchy : ∀ i, CauchySeq (L.reading i)

theorem counted_iff : L.CountedLimit ↔ L.Converges := by
  constructor
  · intro h
    refine ⟨h.cutoff,h.positive,h.spacing,h.period,h.coupling,h.parity,?_⟩
    intro k l f hf
    obtain ⟨n,hn⟩ := order_iff_local.mp hf
    exact (h.bounds l n).cauchy (fun i => h.cauchy ⟨k,l,n,i⟩) ⟨f,hn⟩
  intro h
  refine ⟨h.scaling,L.bounds_iff.mp h.bounded,?_⟩
  rintro ⟨k,l,n,i⟩
  exact h.cauchy l _ (local_order (sampleAt k n i))

def along (φ : ℕ → ℕ) : Regulators where
  c := L.c
  N := L.N ∘ φ
  a := L.a ∘ φ
  β := L.β ∘ φ
  Z := L.Z ∘ φ

variable {L}

lemma Scaling.along (h : L.Scaling) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    (L.along φ).Scaling :=
  ⟨h.cutoff,fun m => h.positive (φ m),h.spacing.comp hφ,h.period.comp hφ,h.coupling.comp hφ,
    fun m => h.parity (φ m)⟩

lemma SampleBounds.along (h : L.SampleBounds) (φ : ℕ → ℕ) : (L.along φ).SampleBounds :=
  fun {_} l n => (h l n).restrict φ

theorem Bounded.samples (h : L.Bounded) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∀ i : ReadIndex, CauchySeq ((L.along φ).reading i) := by
  have hb (i : ReadIndex) : ∃ C, ∀ m, ‖L.reading i m‖ ≤ C :=
    h _ _ (local_order (sampleAt i.1 i.2.2.1 i.2.2.2))
  choose C hc using hb
  let x := fun m i => L.reading i m
  have hk := isCompact_univ_pi fun i => isCompact_closedBall (0:ℂ) (C i)
  obtain ⟨q,_,φ,hφ,ht⟩ := hk.tendsto_subseq (x:=x)
    (fun m => mem_pi.mpr fun i _ => mem_closedBall_zero_iff.mpr (hc i m))
  exact ⟨φ,hφ,fun i => (tendsto_pi_nhds.mp ht i).cauchySeq⟩

theorem Bounded.extract (h : L.Bounded) (hs : L.Scaling) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (L.along φ).Converges := by
  obtain ⟨φ,hφ,hc⟩ := h.samples
  exact ⟨φ,hφ,((L.along φ).counted_iff).mp ⟨hs.along hφ.tendsto_atTop,
    SampleBounds.along (L.bounds_iff.mp h) _,hc⟩⟩

theorem SampleBounds.extract (h : L.SampleBounds) (hs : L.Scaling) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (L.along φ).Converges :=
  Bounded.extract (L.bounds_iff.mpr h) hs

end Regulators
end ChargeLimit.Ordered
