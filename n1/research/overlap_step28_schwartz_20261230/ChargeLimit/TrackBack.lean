import ChargeLimit.Track

/-! Individual limits forced on every tracked sequence are
already genuine iterated-filter limits. -/
noncomputable section
open Filter Set
open scoped Topology
namespace ChargeLimit.Coordinates
variable {p q : (ℕ → Stage) → Prop}

namespace Track

theorem tendsto_iff {X : Type*} {u : Stage → X} {l : Filter X} [l.IsCountablyGenerated] :
    Track (fun σ => Tendsto (u ∘ σ) atTop l) ↔ Tendsto u nested l := by
  refine ⟨?_,tendsto⟩
  rintro ⟨f,hf,hl,hp⟩
  exact (tendsto_of_seq_tendsto (k := f) hp).mono_left hl

theorem eventual_iff {r : Stage → Prop} :
    Track (fun σ => ∀ᶠ n in atTop, r (σ n)) ↔ ∀ᶠ s in nested, r s := by
  refine ⟨?_,eventual⟩
  rintro ⟨f,hf,hl,hp⟩
  exact hl ((eventually_iff_seq_eventually (l := f) (p := r)).mpr hp)

theorem exists_tail {ι : Type*} {r : ι → Stage → Prop} (h : ∃ i, ∀ᶠ s in nested, r i s) :
    Track (fun σ => ∃ i, ∀ᶠ n in atTop, r i (σ n)) := by
  obtain ⟨i,hi⟩ := h
  exact (eventual hi).mono (fun _ hs => ⟨i,hs⟩)

theorem all_valid {r : Stage → Prop} (h : Track p) (hr : ∀ᶠ x in nested, r x) :
    ∃ σ, StrictMono (Prod.fst ∘ σ) ∧ StrictMono (Prod.snd ∘ σ) ∧
      (∀ n, r (σ n)) ∧ p σ := by
  obtain ⟨f,hf,hl,hp⟩ := h
  obtain ⟨σ,hx,hy,hu,ht⟩ := diagonal hl hr
  exact ⟨σ,hx,hy,hu,hp σ ht⟩

end Track
end ChargeLimit.Coordinates
