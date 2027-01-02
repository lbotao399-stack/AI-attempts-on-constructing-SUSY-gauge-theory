import WordWightman
import WordObservables

/-! Reduction of the exact lattice target to sectors whose common domain
is generated algebraically by Schwartz words. The same sequence and the
same probability measure are used, including on exceptional sectors. -/
namespace Paper
open MeasureTheory Filter
open scoped Topology SchwartzMap
noncomputable section

def QuantumTheory.wordGenerated (T : QuantumTheory) : Prop :=
  ∀ Ω : T.domain, (Ω:T.H) = T.vacuum →
    ∀ x : T.domain, x ∈ Submodule.span ℂ {v : T.domain | ∃ w, v = T.word w Ω}

namespace IsWightman
variable {T : QuantumTheory}

theorem word_generated (h : IsWightman T) : T.restrictToWords.wordGenerated :=
  h.restricted_word_span

end IsWightman

theorem word_sectors {S : Type} [MeasurableSpace S] {P : Measure S} {T : S → QuantumTheory}
    (hw : ∀ᵐ s ∂P, IsWightman (T s) ∧ Interacting (T s)) :
    ∀ᵐ s ∂P, IsWightman (T s).restrictToWords ∧ Interacting (T s).restrictToWords ∧
      (T s).restrictToWords.wordGenerated := by
  filter_upwards [hw] with s hs
  exact ⟨hs.1.word_restriction,hs.2.word_restriction,hs.1.word_generated⟩

theorem superYangMills_word_domains :
    SuperYangMills ↔
    ∃ (c : SU2 → ℝ) (N : ℕ → ℕ+) (a β : ℕ → ℝ) (Z : ℕ → Matrix Field Field ℂ)
      (S : Type) (_ : MeasurableSpace S) (P : Measure S) (T : S → QuantumTheory),
      IsCutoff c ∧ (∀ n, 0 < a n) ∧ Tendsto a atTop (𝓝 0) ∧
      Tendsto (fun n => (N n : ℝ) * a n) atTop atTop ∧ Tendsto β atTop atTop ∧
      (∀ n l m, ¬ (l.fermionic ↔ m.fermionic) → Z n l m = 0) ∧ IsProbabilityMeasure P ∧
      (∀ᵐ s ∂P, IsWightman (T s) ∧ Interacting (T s) ∧ (T s).wordGenerated ∧
        Nonempty (Supersymmetry (T s))) ∧
      ∀ {k : ℕ} (l : Fin k → Field) (f : 𝓢(Fin k → Space, ℂ)), TimeOrdered f →
        Integrable (fun s => (T s).schwinger l f) P ∧
        Tendsto (fun n => latticeCorrelation (N:=N n) (a n) (β n) c (Z n) l f)
          atTop (𝓝 (∫ s, (T s).schwinger l f ∂P)) := by
  constructor
  · rintro ⟨c,N,a,β,Z,S,m,P,T,hc,ha,ht,hN,hβ,hZ,hP,hs,hm⟩
    refine ⟨c,N,a,β,Z,S,m,P,fun s => (T s).restrictToWords,hc,ha,ht,hN,hβ,hZ,hP,?_,?_⟩
    · filter_upwards [hs] with s h
      exact ⟨h.1.word_restriction,h.2.1.word_restriction,h.1.word_generated,
        h.2.2.map Supersymmetry.wordRestriction⟩
    · exact fun l f hf => hm l f hf
  · rintro ⟨c,N,a,β,Z,S,m,P,T,hc,ha,ht,hN,hβ,hZ,hP,hs,hm⟩
    refine ⟨c,N,a,β,Z,S,m,P,T,hc,ha,ht,hN,hβ,hZ,hP,?_,hm⟩
    filter_upwards [hs] with s h
    exact ⟨h.1,h.2.1,h.2.2.2⟩

end
end Paper

namespace Paper
open MeasureTheory Filter
open scoped Topology SchwartzMap
noncomputable section

/-- The limit may be matched using the original theories. Supersymmetry
only needs to be constructed on their algebraic word domains. -/
theorem superYangMills_of_restricted_charges
    {c : SU2 → ℝ} {N : ℕ → ℕ+} {a β : ℕ → ℝ} {Z : ℕ → Matrix Field Field ℂ}
    {S : Type} [m : MeasurableSpace S] {P : Measure S} {T : S → QuantumTheory}
    (hc : IsCutoff c) (ha : ∀ n, 0 < a n) (ht : Tendsto a atTop (𝓝 0))
    (hN : Tendsto (fun n => (N n : ℝ) * a n) atTop atTop) (hβ : Tendsto β atTop atTop)
    (hZ : ∀ n l m, ¬ (l.fermionic ↔ m.fermionic) → Z n l m = 0)
    (hP : IsProbabilityMeasure P)
    (hw : ∀ᵐ s ∂P, IsWightman (T s) ∧ Interacting (T s))
    (hs : ∀ᵐ s ∂P, Nonempty (Supersymmetry (T s).restrictToWords))
    (hm : ∀ {k : ℕ} (l : Fin k → Field) (f : 𝓢(Fin k → Space, ℂ)), TimeOrdered f →
      Integrable (fun s => (T s).schwinger l f) P ∧
      Tendsto (fun n => latticeCorrelation (N:=N n) (a n) (β n) c (Z n) l f)
        atTop (𝓝 (∫ s, (T s).schwinger l f ∂P))) :
    SuperYangMills := by
  refine ⟨c,N,a,β,Z,S,m,P,fun s => (T s).restrictToWords,
    hc,ha,ht,hN,hβ,hZ,hP,?_,fun l f hf => hm l f hf⟩
  filter_upwards [word_sectors hw,hs] with s h q
  exact ⟨h.1,h.2.1,q⟩

end
end Paper
