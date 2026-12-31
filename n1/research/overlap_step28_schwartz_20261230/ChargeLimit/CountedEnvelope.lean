import ChargeLimit.ProbeRealization
import ChargeLimit.PatchSampling

/-! Equivalence on a scaling sequence, including one that does not
converge. A violation for any column would persist on a subsequence.
A single further extraction permits testing that same column against
the controlled limit functional. -/
noncomputable section
open Paper Filter
open scoped SchwartzMap Topology
namespace ChargeLimit.Reconstruction
open Physical Ordered Tubes
variable {L : Regulators}

theorem CountedBounds.asymptotic (h : CountedBounds L) (hs : L.Scaling) :
    Asymptotic L := by
  intro k l
  obtain ⟨J,M,hM⟩ := h.2 l
  have hp := control_continuous k J M
  refine ⟨control k J M,hp,fun z hz ε hε => ?_⟩
  by_contra ha
  obtain ⟨σ,hσ,hv⟩ := extraction_of_frequently_atTop (not_eventually.mp ha)
  obtain ⟨τ,hτ,hc⟩ := Regulators.SampleBounds.extract
    (Regulators.SampleBounds.along h.1 σ) (hs.along hσ.tendsto_atTop)
  have ht : Tendsto (σ ∘ τ) atTop atTop := (hσ.comp hτ).tendsto_atTop
  have hc' : (L.along (σ ∘ τ)).Converges := hc
  have hb := (Checks.realizes (Checks.along hM ht) hc' hp).2 z.1
  have he : Envelope (L.along (σ ∘ τ)).table := (h.along ht).envelope hc'
  have hu := (column_limit hc' he (column_along hz (σ ∘ τ))).norm
  obtain ⟨n,hn⟩ := (hu.eventually
    (ge_mem_nhds (hb.trans_lt (lt_add_of_pos_right _ hε)))).exists
  exact hv (τ n) hn

theorem counted_bounds_iff (hs : L.Scaling) : CountedBounds L ↔ Asymptotic L :=
  ⟨fun h => h.asymptotic hs,fun h => h.counted⟩

theorem CountedBounds.extract (h : CountedBounds L) (hs : L.Scaling) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ (L.along σ).Converges ∧ Envelope (L.along σ).table :=
  Asymptotic.extract (h.asymptotic hs) hs

structure Sampled (P : ∀ k, Patch k) (L : Regulators) : Prop where
  scaling : L.Scaling
  bounds : CountedBounds L
  sparse : Sparse P L

theorem sampled_iff (P : ∀ k, Patch k) :
    Sampled P L ↔ L.Converges ∧ Envelope L.table := by
  rw [← sparse_iff P]
  exact ⟨fun h => ⟨h.scaling,h.bounds.asymptotic h.scaling,h.sparse⟩,fun ⟨hs,h,hc⟩ =>
    ⟨hs,h.counted,hc⟩⟩

theorem sampled_regular {P : ∀ k, Patch k} (h : Sampled P L) :
    L.Converges ∧ Ordered.Regular L.table :=
  ((sampled_iff _).mp h).imp_right fun he => he.regular

end ChargeLimit.Reconstruction
