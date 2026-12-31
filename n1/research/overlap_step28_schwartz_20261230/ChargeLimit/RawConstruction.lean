import ChargeLimit.RawWard
import ChargeLimit.FreeSubsequence

/-! No lattice convergence assumption in the construction implication.
All bounds are on finite-regulator readings, with the same triple,
cutoff and renormalization array in all orders. -/
noncomputable section
open Paper Filter
namespace ChargeLimit.Reconstruction
open Physical Ordered Coordinates Reflection
variable {B : TestFamily} {P : ∀ k, Patch k} {L : Regulators} {z y w : ℂ}

structure RawTests (B : TestFamily) (P : ∀ k, Patch k) (L : Regulators) (z y w : ℂ) : Prop where
  scaling : L.Scaling
  bounds : CountedBounds L
  reflected : CountedReflection L
  charts : RawCharts L
  rows : FiniteRows B P L
  ward : RawWard B P L z y w

theorem RawTests.along (h : RawTests B P L z y w) {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) :
    RawTests B P (L.along σ) z y w :=
  ⟨h.scaling.along hσ,h.bounds.along hσ,h.reflected.along hσ,h.charts.along hσ,
    FiniteRows.along h.rows hσ,h.ward.along hσ⟩

theorem raw_iff (B : TestFamily) (P : ∀ k, Patch k) (hn : shrink L = L) :
    RawTests B P L z y w ∧ Sparse P L ∧ (∀ᶠ n in atTop, L.denominator n ≠ 0) ↔
      ChargedLaw L z y w (fun _ => True) := by
  rw [← small_charged_iff B P hn]
  constructor
  · rintro ⟨h,hs,hu⟩
    have ht : Sampled P L := ⟨h.scaling,h.bounds,hs⟩
    exact ⟨⟨ht,hu,h.reflected,(raw_charts_iff ht).mp h.charts⟩,
      (finite_rows_iff B ht).mp h.rows,(raw_ward_iff ht).mp h.ward⟩
  rintro ⟨h,hv,hw⟩
  have ht := h.sampled
  exact ⟨⟨ht.scaling,ht.bounds,h.reflected,(raw_charts_iff ht).mpr h.charts,
    (finite_rows_iff B ht).mpr hv,(raw_ward_iff ht).mpr hw⟩,ht.sparse,h.normalized⟩

theorem RawTests.extract (h : RawTests B P L z y w) (hn : shrink L = L)
    (hs : Free.LatticeShort L) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ChargedLaw (L.along σ) z y w Interacting := by
  obtain ⟨σ,hσ,hc,he⟩ := h.bounds.extract h.scaling
  have ht := (sampled_iff P).mpr ⟨hc,he⟩
  have ha := h.along hσ.tendsto_atTop
  have hb := hs.along hσ.tendsto_atTop
  obtain ⟨g,hg,_,hh⟩ := hb.estimates hc
  have hu : SmallChecks P (L.along σ) :=
    ⟨ht,hh.normalized hc hg,ha.reflected,(raw_charts_iff ht).mp ha.charts⟩
  have hn' : shrink (L.along σ) = L.along σ := congrArg (fun R => Regulators.along R σ) hn
  exact ⟨σ,hσ,hu.charged hn' ((finite_rows_iff B ht).mp ha.rows)
    ((raw_ward_iff ht).mp ha.ward) hb⟩

theorem RawTests.construct (h : RawTests B P L z y w) (hn : shrink L = L)
    (hs : Free.LatticeShort L) : Paper.SuperYangMills := by
  obtain ⟨_,_,hc⟩ := h.extract hn hs
  exact hc.construct

end ChargeLimit.Reconstruction
