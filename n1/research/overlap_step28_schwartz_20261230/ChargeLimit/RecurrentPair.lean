import ChargeLimit.AxialPair

/-! A two-sided recurrence test on just one conjugate pair.
At arbitrarily small fixed physical scales it suffices to hit a
compact annulus cofinally in the cutoff. The inner frequency cannot
be replaced by one cutoff tied to each scale. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology
namespace ChargeLimit.Ordered
open Physical GNS Tubes

def PairWindow (L : Regulators) (g : Test) (b : ℝ) : Prop :=
  ∃ (r : ℕ → ℝ) (A C : ℝ), Tendsto r atTop (𝓝[>] 0) ∧ 0 < A ∧
    ∃ᶠ q in atTop, ∃ᶠ n in atTop,
      A ≤ ‖pairAt (L.finiteTable n) g b (r q)‖ ∧ ‖pairAt (L.finiteTable n) g b (r q)‖ ≤ C

variable {L : Regulators} {g : Test} {r b : ℝ} {k : ℕ}

lemma cutoff_pair (h : L.Converges) (hg : Before g) (hr : 0 < r) :
    Tendsto (fun n => pairAt (L.finiteTable n) g b r) atTop (𝓝 (pairAt L.table g b r)) :=
  (h.limit pairLabels _ (scaled_order hg hr).ordered2).const_mul _

lemma PairWindow.band (he : PairWindow L g b) (h : AxialLimit L) (hg : Before g)
    (D : Split L.table.moment k) (i : Fin D.n) :
    LogBand (D.tables i).moment hg.boundaryTest b := by
  obtain ⟨u,A,C,hu,ha,hf⟩ := he
  refine ⟨u,A,C,hu,ha,?_⟩
  apply (hf.and_eventually (hu.eventually self_mem_nhdsWithin)).mono
  intro q hq
  have hr : 0 < u q := hq.2
  rw [← (D.table i).pair_eq hg hr,h.common D hg hr i]
  have ht := (cutoff_pair (b:=b) h.converges hg hr).norm
  exact ⟨ge_of_tendsto_of_frequently ht (hq.1.mono fun _ h' => h'.1),
    le_of_tendsto_of_frequently ht (hq.1.mono fun _ h' => h'.2)⟩

theorem PairWindow.running (he : PairWindow L g b) (h : AxialLimit L) (hg : Before g)
    (hi : (∫ x, g x) ≠ 0) (hb : b < 8) (D : Split L.table.moment k) (i : Fin D.n) :
    RunningData (D.tables i) :=
  (D.table i).of_log (hg.integral_boundary.symm ▸ hi) hb (he.band h hg D i).sample

theorem AxialLimit.construct (B : TestFamily) (h : AxialLimit L) (hg : Before g)
    (hi : (∫ x, g x) ≠ 0) (hb : b < 8) (he : PairWindow L g b)
    (hw : Passes B (measurements B L.table)) : Paper.SuperYangMills := by
  have ha := h.aggregate
  obtain ⟨D⟩ := ha.spectral.split ha.rank
  exact (ha.signed D).finite_two B (Eventually.of_forall (he.running h hg hi hb D)) hw

end ChargeLimit.Ordered
