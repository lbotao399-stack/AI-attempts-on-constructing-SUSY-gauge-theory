import ChargeLimit.NestedDiagonal
import Mathlib.Order.Filter.Finite

/-! A family of tests of regulator sequences is tracked if one
countably generated filter lying above the iterated filter
forces all of them. This lets us synchronize countably many
orders, resolutions and even different ultraviolet schedules. -/
noncomputable section
open Filter Set
open scoped Topology
namespace ChargeLimit.Coordinates
variable {p q : (ℕ → Stage) → Prop}

def Track (p : (ℕ → Stage) → Prop) : Prop :=
  ∃ f : Filter Stage, f.IsCountablyGenerated ∧ nested ≤ f ∧
    ∀ σ : ℕ → Stage, Tendsto σ atTop f → p σ

namespace Track

theorem mono (h : Track p) (ht : ∀ σ, p σ → q σ) : Track q := by
  obtain ⟨f,hf,hl,hp⟩ := h
  exact ⟨f,hf,hl,fun σ hσ => ht σ (hp σ hσ)⟩

theorem both (h : Track p) (k : Track q) : Track (fun σ => p σ ∧ q σ) := by
  obtain ⟨f,hf,hl,hp⟩ := h
  obtain ⟨g,hg,hu,hq⟩ := k
  exact ⟨f ⊓ g,inferInstance,le_inf hl hu,fun σ hσ =>
    ⟨hp σ (tendsto_inf.mp hσ).1,hq σ (tendsto_inf.mp hσ).2⟩⟩

theorem all {ι : Type*} [Countable ι] {r : ι → (ℕ → Stage) → Prop}
    (h : ∀ i, Track (r i)) : Track (fun σ => ∀ i, r i σ) := by
  choose f hf hl hp using h
  letI (i : ι) : (f i).IsCountablyGenerated := hf i
  exact ⟨⨅ i, f i,inferInstance,le_iInf hl,fun σ hσ i => hp i σ (tendsto_iInf.mp hσ i)⟩

theorem constant {a : Prop} (h : a) : Track (fun _ => a) :=
  ⟨⊤,inferInstance,le_top,fun _ _ => h⟩

theorem pick (h : Track p) :
    ∃ σ, StrictMono (Prod.fst ∘ σ) ∧ StrictMono (Prod.snd ∘ σ) ∧ p σ := by
  obtain ⟨f,hf,hl,hp⟩ := h
  obtain ⟨σ,hx,hy,_,ht⟩ := diagonal hl (Eventually.of_forall (fun _ => trivial))
  exact ⟨σ,hx,hy,hp σ ht⟩

theorem tendsto {X : Type*} {u : Stage → X} {l : Filter X} [l.IsCountablyGenerated]
    (h : Tendsto u nested l) : Track (fun σ => Tendsto (u ∘ σ) atTop l) :=
  ⟨comap u l,inferInstance,h.le_comap,fun _ hσ => tendsto_comap_iff.mp hσ⟩

theorem eventual {r : Stage → Prop} (h : ∀ᶠ s in nested, r s) :
    Track (fun σ => ∀ᶠ n in atTop, r (σ n)) :=
  ⟨𝓟 {s | r s},inferInstance,le_principal_iff.mpr h,fun _ hσ => tendsto_principal.mp hσ⟩

end Track
end ChargeLimit.Coordinates
