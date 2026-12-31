import ChargeLimit.ExactRank
import ChargeLimit.FiniteConstruction

/-! A rank test on the aggregate replaces the finite-support assumption.
Once one finite decomposition exists, even a competing decomposition
on a general parameter space has the same law, provided its compact
Gram forms are dominated in mean by those of the aggregate. -/
noncomputable section
open Paper Filter MeasureTheory
namespace ChargeLimit.Ordered
open Physical GNS Cells

variable {S S' : Type} [MeasurableSpace S] [MeasurableSpace S']
  {P : Measure S} {P' : Measure S'} {D : S → Data} {E : S' → Data}
  {L L' : Regulators} {C : ℝ} {k : ℕ}

theorem SignedLimits.rank_iff (h : SignedLimits L P D)
    (hd : Dominates P (fun s => (D s).moment) L.table.moment C)
    (hs : ∀ᵐ s ∂P, BasicData (D s)) :
    RankAtMost L.table.moment k ↔ AtMostTables P D k := by
  refine ⟨rank_bound hd hs,fun ha => ?_⟩
  have hm := (h.word_mean ha.finite (hs.mono fun _ g => g.regular)).2.compact
  exact (hm.rank_iff hs).mpr ha

theorem SignedLimits.force_finite (h : SignedLimits L P D) (hf : FiniteTables P D)
    (hs : ∀ᵐ s ∂P, BasicData (D s))
    (hd : Dominates P' (fun s => (E s).moment) L.table.moment C)
    (gs : ∀ᵐ s ∂P', BasicData (E s)) : FiniteTables P' E := by
  have hm := (h.word_mean hf (hs.mono fun _ g => g.regular)).2.compact
  obtain ⟨U,hU,hu⟩ := hf
  have hr : RankAtMost L.table.moment (Nat.card U) :=
    (hm.rank_iff hs).mpr ⟨U,hU,le_rfl,hu⟩
  exact (rank_bound hd gs hr).finite

theorem dominated_law (h : SignedLimits L P D) (hf : FiniteTables P D)
    (hs : ∀ᵐ s ∂P, BasicData (D s))
    (g : SignedLimits L' P' E) (gs : ∀ᵐ t ∂P', BasicData (E t))
    (hd : Dominates P' (fun s => (E s).moment) L.table.moment C)
    (ha : ∀ k, Agrees L.table L'.table k) {G : Data → ℂ} (hg : Respects G) :
    (∫ s, G (D s) ∂P) = ∫ t, G (E t) ∂P' :=
  finite_law h hf hs g (h.force_finite hf hs hd gs) gs ha hg

theorem SignedLimits.rank_construction (B : TestFamily) (h : SignedLimits L P D)
    (hd : Dominates P (fun s => (D s).moment) L.table.moment C)
    (hs : ∀ᵐ s ∂P, BasicData (D s)) (hr : RankAtMost L.table.moment k)
    (he : EnergyNumbers (entry L.table.moment))
    (hp : PairEstimates L.table (tile standard) 2)
    (hz : Passes B (measurements B L.table)) : Paper.SuperYangMills :=
  h.finite_construction B (rank_bound hd hs hr).finite hs he hp hz

end ChargeLimit.Ordered
