import WindowDiagonal
import TranslationLimit

/-! The selection and the symmetry are on the same sequence of actual
Wilson readings. There is no extraction depending on translation or test. -/
namespace Paper.Occupied
open Filter
open scoped Topology SchwartzMap

/-- Pointwise boundedness on fixed, ordered, compactly supported joint tests
gives one translation-invariant subsequential limit for all mixed fields.
There is no separate assumption about a translated sequence or the seam. -/
theorem lattice_translation_subsequence
    (N : ℕ → ℕ+) (a β : ℕ → ℝ) (w : SU2 → ℝ) (Z : ℕ → Matrix Field Field ℂ)
    (ha : ∀ n, 0 < a n) (hz : Tendsto a atTop (𝓝 0))
    (hn : Tendsto (fun n => ((N n).val : ℝ) * a n) atTop atTop)
    (hb : ∀ k (l : Fin k → Field) (f : 𝓢(Fin k → Space,ℂ)), TimeOrdered f →
      ∃ C : ℝ, ∀ᶠ n in atTop, ‖latticeCorrelation (N:=N n) (a n) (β n) w (Z n) l f‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (L : (k : ℕ) → (Fin k → Field) → 𝓢(Fin k → Space,ℂ) → ℂ),
      StrictMono φ ∧ ∀ k (l : Fin k → Field) (f : 𝓢(Fin k → Space,ℂ)), TimeOrdered f →
        Tendsto (fun n => latticeCorrelation (N:=N (φ n)) (a (φ n)) (β (φ n)) w
          (Z (φ n)) l f) atTop (𝓝 (L k l f)) ∧ ∀ v : Space,
        ∃ g : 𝓢(Fin k → Space,ℂ), TimeOrdered g ∧
          (⇑g = fun y => f (y + (fun _ => v))) ∧ L k l g = L k l f := by
  obtain ⟨φ,hφ,hs⟩ := lattice_timeOrdered_subsequence (fun _ : Unit => N)
    (fun _ => a) (fun _ => β) (fun _ _ => w) (fun _ => Z) (fun _ => hb)
  choose! L hL using hs ()
  refine ⟨φ,L,hφ,fun k l f hf => ⟨hL k l f hf,?_⟩⟩
  exact Reflection.latticeLimit_translation (N ∘ φ) (a ∘ φ) (β ∘ φ) w (Z ∘ φ) l
    (fun n => ha (φ n)) (hz.comp hφ.tendsto_atTop) (hn.comp hφ.tendsto_atTop)
    (L k l) (hL k l) hf

end Paper.Occupied
