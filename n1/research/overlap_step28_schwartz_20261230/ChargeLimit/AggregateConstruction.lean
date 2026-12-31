import ChargeLimit.AggregateLimit

/-! Sufficient construction theorem on the signed unseparated lattice table.
The finite sector law is constructed inside the proof. -/
noncomputable section
open Paper MeasureTheory Filter
namespace ChargeLimit.Ordered
open Physical GNS Cells
variable (B : TestFamily) {k : ℕ} {L : Regulators} {f : Test} {b : ℝ}

theorem AggregateLimit.construct (h : AggregateLimit L k) (hc : HasCompactSupport (⇑f))
    (hi : (∫ x, f x) ≠ 0) (hb : b < 8) (hp : PairEstimates L.table f b)
    (hz : Passes B (measurements B L.table)) : Paper.SuperYangMills := by
  obtain ⟨A⟩ := h.spectral.split h.rank
  exact (h.signed A).finite_common B (finite_tables _ _)
    (Eventually.of_forall fun i => (A.table i).toBasicData) h.spectral.energy hc hi hb hp hz

theorem aggregate_construction (h : AggregateLimit L k)
    (hp : PairEstimates L.table (tile standard) 2)
    (hz : Passes B (measurements B L.table)) : Paper.SuperYangMills :=
  h.construct B (tile_compact standard) (by rw [tile_integral]; exact one_ne_zero)
    (by norm_num) hp hz

theorem aggregate_reproduction (L : Regulators) (k : ℕ) : AggregateLimit L k ↔
    L.Converges ∧ ∃ m : Word → ℂ, SpectralMoments m ∧ RankAtMost m k ∧
      ∀ n, Agrees L.table (Tubes.euclidean m) n := by
  constructor
  · intro h
    obtain ⟨hr,he⟩ := h.spectral.table
    exact ⟨h.converges,_,h.spectral,h.rank,(agrees_iff h.regular hr).mpr he.symm⟩
  rintro ⟨hc,m,hs,hk,ha⟩
  obtain ⟨hr,he⟩ := hs.table
  have ht := hr.congr ha
  have hm := ((agrees_iff ht hr).mp ha).trans he
  exact ⟨hc,ht,by rwa [hm],by rwa [hm]⟩

end ChargeLimit.Ordered
