import ChargeLimit.SplitTable
import ChargeLimit.FiniteConstruction

/-! Criterion for obtaining a finite Wightman sector law from the signed
lattice correlations. All the tests on the left hand side concern the
single unseparated table. -/
noncomputable section
open Paper MeasureTheory Filter
namespace ChargeLimit.Ordered
open Physical GNS

structure AggregateLimit (L : Regulators) (k : ℕ) : Prop where
  converges : L.Converges
  regular : Ordered.Regular L.table
  spectral : SpectralMoments L.table.moment
  rank : RankAtMost L.table.moment k

variable {S : Type} [MeasurableSpace S] {P : Measure S} {D : S → Data}
    {k : ℕ} {L : Regulators}

theorem SignedLimits.converges (h : SignedLimits L P D) : L.Converges :=
  ⟨h.cutoff,h.positive,h.spacing,h.period,h.coupling,h.parity,
    fun _ _ hf => (h.limits _ _ hf).2.cauchySeq⟩

theorem SignedLimits.aggregate (h : SignedLimits L P D) (ht : AtMostTables P D k)
    (hs : ∀ᵐ s ∂P, WightmanData (D s)) : AggregateLimit L k := by
  haveI := h.probability
  obtain ⟨hr,hm⟩ := h.word_mean ht.finite (hs.mono fun _ g => g.regular)
  have hb := hs.mono fun _ g => g.toBasicData
  have hf := hm.fields hr (hs.mono fun _ g => g.numbers)
  have hi := hm.invariant (hs.mono fun _ g => g.numbers.invariant)
  have he := hm.energy (hs.mono fun _ g => g.energy)
  exact ⟨h.converges,hr,⟨hf,hi,he⟩,(hm.compact.rank_iff hb).mpr ht⟩

namespace AggregateLimit
variable (h : AggregateLimit L k)
include h

theorem signed (A : Split L.table.moment k) : SignedLimits L A.law A.tables := by
  have g := h.converges
  refine ⟨g.cutoff,g.positive,g.spacing,g.period,g.coupling,g.parity,A.probability,?_⟩
  intro n l f hf
  have ht := A.average (fun i => (A.tables i).get l f)
  refine ⟨ht.integrable,?_⟩
  rw [ht.mean,← (A.tests h.regular rfl).data l f hf]
  exact g.limit l f hf

theorem atomic :
    ∃ (n : ℕ) (P : Measure (Fin n)) (R : Fin n → Data), n ≤ k ∧
      SignedLimits L P R ∧ (∀ i, WightmanData (R i)) ∧ Function.Injective (fun i => (R i).key) ∧
      (∀ i, 0 < P.real {i}) ∧ ∀ j, RankAtMost L.table.moment j ↔ n ≤ j := by
  obtain ⟨A⟩ := h.spectral.split h.rank
  exact ⟨A.n,A.law,A.tables,A.bound,h.signed A,A.table,A.injective,
    fun i => by rw [A.mass_real]; exact A.pos i,fun _ => A.rank_iff⟩

end AggregateLimit

theorem aggregate_iff : AggregateLimit L k ↔
    ∃ (S : Type) (_ : MeasurableSpace S) (P : Measure S) (R : S → Data),
      SignedLimits L P R ∧ AtMostTables P R k ∧ (∀ᵐ s ∂P, WightmanData (R s)) := by
  constructor
  · intro h
    obtain ⟨A⟩ := h.spectral.split h.rank
    have hw := Eventually.of_forall (f:=ae A.law) A.table
    exact ⟨_,_,_,_,h.signed A,(A.word_mean.compact.rank_iff
      (hw.mono fun _ g => g.toBasicData)).mp h.rank,hw⟩
  rintro ⟨S,ms,P,R,hs,ht,hw⟩
  exact hs.aggregate ht hw

end ChargeLimit.Ordered
