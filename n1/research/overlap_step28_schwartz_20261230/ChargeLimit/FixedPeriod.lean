import ChargeLimit.StageSelection

/-! The double limit in the physical volume argument. A fixed
coupling correction survives in the actual action. Only the bare
coefficient is used in the correlation comparisons. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology
namespace ChargeLimit.Coordinates.Grid
open Ordered
variable {G : Grid} {D : Data}

structure FixedPeriods (G : Grid) (d : ℕ → ℝ) (ζ : Stage → ℝ) (κ : ℝ) : Prop where
  cutoff : IsCutoff G.c
  good : ∀ᶠ i in atTop, ∀ᶠ j in atTop, G.valid (i,j)
  spacing : ∀ᶠ i in atTop, Tendsto (fun j => G.a (i,j)) atTop (𝓝 0)
  length : ∀ᶠ i in atTop, Tendsto (fun j => G.period (i,j)) atTop (𝓝 (d i))
  decompactify : Tendsto d atTop atTop
  shifted : ∀ᶠ i in atTop, Tendsto (fun j => ζ (i,j)) atTop atTop
  bare : ∀ᶠ i in atTop, ∀ᶠ j in atTop, G.β (i,j) = ζ (i,j) - 2 * κ

theorem FixedPeriods.scaling {d : ℕ → ℝ} {ζ : Stage → ℝ} {κ : ℝ}
    (h : G.FixedPeriods d ζ κ) : G.Scaling := by
  refine ⟨h.cutoff,nested_iff.mpr h.good,?_,?_,?_⟩
  · intro s hs
    exact nested_iff.mpr (h.spacing.mono fun i hi => hi hs)
  · apply tendsto_atTop.mpr
    intro b
    apply nested_iff.mpr
    filter_upwards [h.length,h.decompactify.eventually (eventually_gt_atTop b)] with i hi hb
    exact hi.eventually (le_mem_nhds hb)
  apply tendsto_atTop.mpr
  intro b
  apply nested_iff.mpr
  filter_upwards [h.shifted,h.bare] with i hi he
  filter_upwards [hi.eventually (eventually_ge_atTop (b + 2 * κ)),he] with j hb hj
  rw [hj]
  exact le_sub_iff_add_le.mpr hb

structure Comparisons (G : Grid) (u : ℕ → Data) (D : Data) : Prop where
  inner : ∀ p i, ∀ᶠ m in atTop,
    Tendsto (fun n => G.observation (m,n) p i) atTop (𝓝 (target (u m) p i))
  outer : ∀ p i, Tendsto (fun m => target (u m) p i) atTop (𝓝 (target D p i))

lemma Comparisons.reaches {u : ℕ → Data} (h : G.Comparisons u D) : G.Reaches D :=
  fun p i => nested_of_limits (fun x => G.observation x p i) (h.inner p i) (h.outer p i)

variable {S : Type} [MeasurableSpace S] {P : Measure S} {A : S → Data}
    {d : ℕ → ℝ} {ζ : Stage → ℝ} {κ : ℝ} {u : ℕ → Data}

theorem FixedPeriods.signed (h : G.FixedPeriods d ζ κ) (hb : G.Bounded)
    (hc : G.Comparisons u (averageData P A)) (hp : IsProbabilityMeasure P)
    (ha : Absolute P A) (hw : ∀ᵐ s ∂P, WightmanData (A s)) :
    ∃ σ : ℕ → Stage, StrictMono (Prod.fst ∘ σ) ∧ StrictMono (Prod.snd ∘ σ) ∧
      SignedLimits (G.curve σ).full P A := by
  obtain ⟨σ,ht⟩ := select h.scaling hb hc.reaches
  exact ⟨σ,ht.outer,ht.inner,ht.signed hp ha hw⟩

end ChargeLimit.Coordinates.Grid
