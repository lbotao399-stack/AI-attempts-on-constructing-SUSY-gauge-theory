import ChargeCovariant

/-! # Reduction to tests on the original fields
All regulated weak limits, both operators, covariance, vacuum annihilation,
the adjoint pairing, both anticommutators and the nonzero action coefficient
follow from the stated current tests. -/
namespace Paper
open MeasureTheory Filter
open scoped Topology SchwartzMap
noncomputable section

namespace IsWightman

theorem supersymmetry_from_current_tests {T : QuantumTheory} (hw : IsWightman T)
    {Ω : T.domain} (hΩ : (Ω:T.H) = T.vacuum) (hne : ∃ f g, T.twoPoint Ω f g ≠ 0)
    {z y w : ℂ} (H : WardInputs T Ω z y w) :
    Nonempty (Supersymmetry T.restrictToWords) :=
  hw.supersymmetry_of_original_ward conserved_charge_covariance hΩ hne H

end IsWightman

theorem superYangMills_from_current_tests
    {c : SU2 → ℝ} {N : ℕ → ℕ+} {a β : ℕ → ℝ} {Z : ℕ → Matrix Field Field ℂ}
    {S : Type} [MeasurableSpace S] {P : Measure S} {T : S → QuantumTheory}
    (hc : IsCutoff c) (ha : ∀ n, 0 < a n) (ht : Tendsto a atTop (𝓝 0))
    (hN : Tendsto (fun n => (N n : ℝ) * a n) atTop atTop) (hβ : Tendsto β atTop atTop)
    (hZ : ∀ n l m, ¬ (l.fermionic ↔ m.fermionic) → Z n l m = 0)
    (hP : IsProbabilityMeasure P)
    (hw : ∀ᵐ s ∂P, IsWightman (T s) ∧ Interacting (T s))
    (hward : ∀ᵐ s ∂P, ∃ Ω : (T s).domain, (Ω:(T s).H) = (T s).vacuum ∧
      ∃ z y w : ℂ, WardInputs (T s) Ω z y w)
    (hm : ∀ {k : ℕ} (l : Fin k → Field) (f : 𝓢(Fin k → Space, ℂ)), TimeOrdered f →
      Integrable (fun s => (T s).schwinger l f) P ∧
      Tendsto (fun n => latticeCorrelation (N:=N n) (a n) (β n) c (Z n) l f)
        atTop (𝓝 (∫ s, (T s).schwinger l f ∂P))) :
    SuperYangMills := by
  exact superYangMills_of_local_ward conserved_charge_covariance hc ha ht hN hβ hZ hP hw hward hm

end
end Paper
