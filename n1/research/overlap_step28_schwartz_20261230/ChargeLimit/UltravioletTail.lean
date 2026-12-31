import ChargeLimit.UltravioletLocate
import ChargeLimit.UltravioletSignal

/-! Keep the two eventual quantifiers in order. A single fixed
accuracy in the two-point test suffices for this lower bound. -/
noncomputable section
open Paper MeasureTheory Filter
open scoped Topology SchwartzMap
namespace ChargeLimit.Ultraviolet
open Ordered Cubes
variable {N : ℕ+} {k : ℕ} {a r : ℝ}
open Physical Tubes
variable {L : Regulators} {g : Test}
variable {s z : ℕ → ℝ}

theorem tail {ι : Type} {l : Filter ι} (R : ι → Regulators) (j : ι → ℕ)
    (ha : ∀ᶠ u in l, 0 < (R u).a (j u))
    (hl : Tendsto (fun u => (R u).a (j u)) l (𝓝 0))
    (hg : Free.Probe g) (hz : Free.Matched s z) (hs : ∀ q, 0 < s q)
    (ht : ∀ᶠ q in atTop, ∀ᶠ u in l,
      ‖Free.normPair ((R u).finiteTable (j u)) g (s q) (z q) - Free.mean g‖ ≤
        ‖Free.mean g‖ / 2) :
    ∃ b B δ : ℝ, 0 < b ∧ 0 < B ∧ 0 < δ ∧
      ∀ᶠ q in atTop, ∀ᶠ u in l, Large b B δ (s q) (R u) (j u) := by
  obtain ⟨ε,hε,he⟩ := signal hg hz hs
  obtain ⟨b,B,δ,hb,hB,hδ,hw⟩ := locate hg.toBefore hε
  refine ⟨b,B,δ,hb,hB,hδ,?_⟩
  filter_upwards [he,ht] with q hq hq'
  filter_upwards [ha,hl.eventually (gt_mem_nhds (hs q)),hq'] with u hu hv hd
  exact hw (hs q) _ _ hu hv.le (hq _ hd)

theorem separated_sites (hl : L.Scaling) (hg : Free.Probe g) (hz : Free.Matched s z)
    (h : Free.LatticeComparison L g s z) :
    ∃ b B δ : ℝ, 0 < b ∧ 0 < B ∧ 0 < δ ∧
      ∀ᶠ q in atTop, ∀ᶠ n in atTop, Large b B δ (s q) L n :=
  tail (fun _ => L) id (Eventually.of_forall hl.positive) hl.spacing hg hz h.pos
    (h.two _ (half_pos (norm_pos_iff.mpr hg.mean_ne)))

end ChargeLimit.Ultraviolet
