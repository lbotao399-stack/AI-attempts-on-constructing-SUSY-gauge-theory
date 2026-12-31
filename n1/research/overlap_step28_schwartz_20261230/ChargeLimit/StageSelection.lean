import ChargeLimit.StageGrid

/-! Synchronize all orders with the spacing, physical period and
microscopic coupling. The selected sequence consists of actual
entries of the array, including the original field matrices. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology SchwartzMap
namespace ChargeLimit.Coordinates.Grid
open Ordered
variable {G : Grid} {D : Data} {S : Type} [MeasurableSpace S]
    {P : Measure S} {A : S → Data}

def Absolute (P : Measure S) (A : S → Data) : Prop :=
  ∀ (p : Panel), OnSamples P (fun s (f : localTests p.1 p.2.2) => (A s).get (labels p.2.1) f.val)

structure Selected (G : Grid) (σ : ℕ → Stage) (D : Data) : Prop where
  outer : StrictMono (Prod.fst ∘ σ)
  inner : StrictMono (Prod.snd ∘ σ)
  scaling : (G.curve σ).full.Scaling
  bounds : ∀ {k} (v : Fin k → Label) n,
    SampleBound ((G.curve σ).full.restrict (labels v) n)
  limits : ∀ p i, Tendsto (fun m => G.observation (σ m) p i) atTop (𝓝 (target D p i))

theorem select (hs : G.Scaling) (hb : G.Bounded) (ht : G.Reaches D) :
    ∃ σ : ℕ → Stage, G.Selected σ D := by
  choose J M hm using hb
  let f := comap G.a (𝓝 0) ⊓ comap G.period atTop ⊓ comap G.β atTop ⊓
    comap G.observation (𝓝 (target D))
  have ho : Tendsto G.observation nested (𝓝 (target D)) :=
    tendsto_pi_nhds.mpr fun p => tendsto_pi_nhds.mpr (ht p)
  have hf : nested ≤ f := le_inf
    (le_inf (le_inf hs.spacing.le_comap hs.length.le_comap) hs.coupling.le_comap) ho.le_comap
  obtain ⟨σ,hx,hy,hv,hu,ha⟩ := simultaneous hf hs.good hm
  obtain ⟨hu,ho⟩ := tendsto_inf.mp hu
  obtain ⟨hu,hβ⟩ := tendsto_inf.mp hu
  obtain ⟨ha₀,hp⟩ := tendsto_inf.mp hu
  have hs₀ := tendsto_comap_iff.mp ha₀
  have hc := tendsto_comap_iff.mp hβ
  refine ⟨σ,hx,hy,⟨hs.cutoff,fun n => (hv n).1,hs₀,
    tendsto_comap_iff.mp hp,hc,fun n => expand_graded (hv n).2⟩,
    fun {k} v n => curve_bound ⟨k,v,n⟩ (ha _),?_⟩
  exact fun p => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_comap_iff.mp ho) p)

theorem Selected.independent {σ : ℕ → Stage} (h : G.Selected σ (averageData P A))
    (hp : IsProbabilityMeasure P) (ha : Absolute P A) : Independent (G.curve σ).full P A :=
  ⟨h.scaling,hp,h.bounds,fun {k} v n => ha ⟨k,v,n⟩,fun {k} v n i => h.limits ⟨k,v,n⟩ i⟩

theorem Selected.signed {σ : ℕ → Stage} (h : G.Selected σ (averageData P A))
    (hp : IsProbabilityMeasure P) (ha : Absolute P A)
    (hw : ∀ᵐ s ∂P, WightmanData (A s)) : SignedLimits (G.curve σ).full P A := by
  have ht := (h.independent hp ha).signed hw
  rwa [Scheme.canonical] at ht

end ChargeLimit.Coordinates.Grid
