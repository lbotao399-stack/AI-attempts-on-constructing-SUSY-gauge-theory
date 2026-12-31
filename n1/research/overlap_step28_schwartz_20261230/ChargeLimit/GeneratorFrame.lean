import ChargeLimit.AggregateLimit

/-! A specified finite set of vacuum generators. Its coordinate
readings separate the sectors of every finite ergodic splitting.
The criterion uses only the aggregate Gram form. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace ChargeLimit.Ordered
open Physical
variable {D : Data}

lemma BasicData.cuts (h : BasicData D) (w : Word) :
    Tendsto (fun n => D.moment (truncate n w)) atTop (𝓝 (D.moment w)) := by
  rw [← h.number (kinBase h.baseModel)]
  exact tendsto_const_nhds.inner (𝕜:=ℂ) (vec_cuts h.baseModel w)

end ChargeLimit.Ordered
namespace ChargeLimit.GNS
open Ordered Physical

structure Generates (m : Word → ℂ) {j : ℕ} (v : Fin j → Word) : Prop where
  compact : ∀ i, CompactWord (v i)
  span : ∀ w, CompactWord w → ∃ a : Fin j → ℂ,
    Vanishes m (ket w - ∑ i, a i • ket (v i))

variable {m : Word → ℂ} {j k : ℕ} {v : Fin j → Word}

theorem Generates.rank (h : Generates m v) : RankAtMost m j :=
  ⟨fun i => ket (v i),fun i => compact_ket (h.compact i),h.span⟩

namespace Split
variable (A : Split m k)

lemma basic (i : Fin A.n) : BasicData (A.tables i) := (A.table i).toBasicData

lemma zero (u : Formal) (hu : u ∈ compactSums) (hv : Vanishes m u) (i : Fin A.n) :
    readSum (A.M i) u = 0 := by
  have hs := Eventually.of_forall (f:=ae A.law) fun i => (A.basic i).numbers.state
  have he := A.word_mean.compact.dominates.zero_mean hs hu hv
  rw [← A.number]
  exact A.ae_iff.mp he i

lemma coordinates (h : Generates m v) (w : Word) (hw : CompactWord w) :
    ∃ a : Fin j → ℂ, ∀ i, A.M i w = ∑ t, a t * A.M i (v t) := by
  obtain ⟨a,ha⟩ := h.span w hw
  have hu : ket w - ∑ i, a i • ket (v i) ∈ compactSums :=
    compactSums.sub_mem (compact_ket hw)
    (compactSums.sum_mem fun i _ =>
      compactSums.smul_mem (a i) (compact_ket (h.compact i)))
  refine ⟨a,fun i => ?_⟩
  simpa only [map_sub,map_sum,map_smul,read_ket,smul_eq_mul,sub_eq_zero] using (A.zero _ hu ha i)

lemma cut_limit (i : Fin A.n) (w : Word) :
    Tendsto (fun n => A.M i (truncate n w)) atTop (𝓝 (A.M i w)) := by
  rw [← A.number]
  exact (A.basic i).cuts w

theorem separate (h : Generates m v) {i i' : Fin A.n} (he : ∀ t, A.M i (v t) = A.M i' (v t)) :
    i = i' := by
  apply A.distinct
  funext w
  apply tendsto_nhds_unique (A.cut_limit i w)
  apply (A.cut_limit i' w).congr
  intro n
  obtain ⟨a,ha⟩ := A.coordinates h _ (truncated_compact n w)
  rw [ha,ha]
  exact Finset.sum_congr rfl fun t _ => congrArg _ (he t).symm

end Split
end ChargeLimit.GNS
