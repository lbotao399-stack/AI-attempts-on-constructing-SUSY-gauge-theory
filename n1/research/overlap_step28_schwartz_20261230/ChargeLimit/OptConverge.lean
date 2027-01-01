import ChargeLimit.OptField

/-! Compactness with identification of every subfilter limit gives convergence of all secants. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Optimum
open Tree (Mat Vec Tangent Links block kinetic effective)
variable {N : ℕ+} {i j : Fin 4} {x : Lattice N} {l : Filter ℝ}

variable {U V : ℝ → GaugeField N} {A B : Links N} {u : ℝ → GaugeField (N*2)} {D : Links (N*2)}

lemma convergence {E : Type} [TopologicalSpace E] {Q : ℝ → E} {Z : E} {S : Set E}
    (hS : IsCompact S) (hs : ∀ᶠ t in 𝓝[≠] 0, Q t ∈ S)
    (hid : ∀ (l : Filter ℝ), l.NeBot → Approach l → ∀ X : E, Tendsto Q l (𝓝 X) → X = Z) :
    Tendsto Q (𝓝[≠] 0) (𝓝 Z) := by
  refine tendsto_def.mpr fun V hV => ?_
  by_contra hn
  have hbad : ∃ᶠ t in 𝓝[≠] 0, Q t ∉ V := by
    exact not_eventually.mp (show ¬ ∀ᶠ t in 𝓝[≠] 0, Q t ∈ V from hn)
  let g := (𝓝[≠] (0:ℝ)) ⊓ 𝓟 {t | Q t ∉ V}
  haveI : g.NeBot := frequently_iff_neBot.mp hbad
  have hg : g ≤ 𝓝[≠] 0 := inf_le_left
  obtain ⟨X,_,hc⟩ := hS.exists_mapClusterPt_of_frequently (hs.filter_mono hg).frequently
  let l := g ⊓ comap Q (𝓝 X)
  haveI : l.NeBot := by
    apply inf_neBot_iff.mpr
    intro s hs t ht
    obtain ⟨c,hc',hh⟩ := mem_comap.mp ht
    obtain ⟨x,hx,he⟩ := frequently_iff.mp (mapClusterPt_iff_frequently.mp hc c hc') hs
    exact ⟨x,hx,hh he⟩
  have hl : l ≤ g := inf_le_left
  have ht : Tendsto Q l (𝓝 X) := tendsto_iff_comap.mpr inf_le_right
  have he := hid l ‹l.NeBot› (hl.trans hg) X ht
  have hv : ∀ᶠ t in l, Q t ∉ V := by
    have : ∀ᶠ t in g, Q t ∉ V := (show g ≤ 𝓟 {t | Q t ∉ V} from inf_le_right) (by simp)
    exact this.filter_mono hl
  rw [he] at ht
  obtain ⟨t,h₁,h₂⟩ := (hv.and (ht.eventually hV)).exists
  exact h₁ h₂

end ChargeLimit.Optimum
