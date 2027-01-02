import WardRestriction

/-! Reduction for the entire measure of continuum sectors. Couplings and
vacuum vectors may be chosen separately in each sector. Neither measurable
charges nor simultaneous choices of those parameters are needed. -/
namespace Paper
open MeasureTheory Filter
open scoped Topology SchwartzMap
noncomputable section

theorem superYangMills_of_local_ward (cov : ChargeCovariance)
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
  refine superYangMills_of_restricted_charges hc ha ht hN hβ hZ hP hw ?_ hm
  filter_upwards [hw,hward] with s h H
  obtain ⟨Ω,hΩ,z,y,w,hinputs⟩ := H
  exact h.1.supersymmetry_of_original_ward cov hΩ (h.2 Ω hΩ).1 hinputs

end
end Paper
