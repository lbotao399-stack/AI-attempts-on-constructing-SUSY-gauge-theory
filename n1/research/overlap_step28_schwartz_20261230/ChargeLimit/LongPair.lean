import ChargeLimit.RemoteMean
import ChargeLimit.LatticeComparison
import ChargeLimit.AggregateLimit

/-! A long-range order parameter using the finite, signed two-point
correlations only. The cutoff limit comes first at every fixed
separation. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology
namespace ChargeLimit.Ordered
open GNS Physical Tubes

def LongPair (L : Regulators) (g : Test) : Prop :=
  ∃ δ > (0:ℝ), ∃ᶠ j in atTop, ∃ᶠ n in atTop, δ ≤ (remotePair (L.finiteTable n) g j).re

variable {S : Type} [MeasurableSpace S] {P : Measure S} {D : S → Data}
    {L : Regulators} {g : Test} {z : ℝ} {k : ℕ}

lemma cutoff_remote (h : L.Converges) (hg : Before g) (j : ℕ) :
    Tendsto (fun n => (remotePair (L.finiteTable n) g j).re)
      atTop (𝓝 (remotePair L.table g j).re) :=
  Complex.continuous_re.continuousAt.tendsto.comp
    (h.limit pairLabels _ (hg.retreat j).ordered.ordered2)

lemma long_pair_iff (h : L.Converges) (hg : Before g)
    (ht : Tendsto (fun n => (remotePair L.table g n).re) atTop (𝓝 z)) :
    LongPair L g ↔ 0 < z := by
  constructor
  · rintro ⟨δ,hδ,hf⟩
    exact hδ.trans_le (ge_of_tendsto_of_frequently ht (hf.mono fun j hj =>
      ge_of_tendsto_of_frequently (cutoff_remote h hg j) hj))
  intro hz
  refine ⟨z/2,half_pos hz,Eventually.frequently ?_⟩
  filter_upwards [ht.eventually (lt_mem_nhds (half_lt_self hz))] with j hj
  apply Eventually.frequently
  filter_upwards [(cutoff_remote h hg j).eventually (lt_mem_nhds hj)] with n hn
  exact hn.le

theorem SignedLimits.long_pair (h : SignedLimits L P D) (hw : ∀ᵐ s ∂P, WightmanData (D s))
    (hg : Before g) :
    LongPair L g ↔ ¬ (∀ᵐ s ∂P, (D s).moment (singleWord g) = 0) := by
  obtain ⟨hi,ht⟩ := h.remote hw hg
  have hp : 0 ≤ᵐ[P] fun s => ‖(D s).moment (singleWord g)‖^2 :=
    Eventually.of_forall fun _ => sq_nonneg _
  rw [long_pair_iff h.converges hg ht,lt_iff_le_and_ne,
    and_iff_right (integral_nonneg_of_ae hp),ne_comm,Ne,integral_eq_zero_iff_of_nonneg_ae hp hi]
  simp [Filter.EventuallyEq]

lemma single_compact (hg : Before g) : CompactWord (singleWord g) := by
  intro e he
  rw [singleWord,List.mem_singleton] at he
  exact he.symm ▸ hg.compact

theorem AggregateLimit.remote (h : AggregateLimit L k) (hg : Before g) :
    Tendsto (fun n => (remotePair L.table g n).re) atTop
      (𝓝 (fixedSquare L.table.moment (ket (singleWord g)))) := by
  obtain ⟨A⟩ := h.spectral.split h.rank
  have hs := Eventually.of_forall (f:=ae A.law) A.table
  rw [A.word_mean.compact.fixed (hs.mono fun _ hi => hi.toBasicData)
    (compact_ket (single_compact hg))]
  simp only [read_ket]
  exact ((h.signed A).remote hs hg).2

theorem AggregateLimit.long_pair (h : AggregateLimit L k) (hg : Before g) :
    LongPair L g ↔ ¬ Vanishes L.table.moment (ket (singleWord g)) := by
  obtain ⟨A⟩ := h.spectral.split h.rank
  have hs := Eventually.of_forall (f:=ae A.law) A.table
  rw [(h.signed A).long_pair hs hg,A.word_mean.compact.vanishes
    (hs.mono fun _ hi => hi.toBasicData) (compact_ket (single_compact hg))]
  simp only [read_ket]

end ChargeLimit.Ordered
