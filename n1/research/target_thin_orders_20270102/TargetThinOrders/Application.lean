import TargetThinOrders.Criterion

/-! Simultaneous projection of the original separated word. Each fixed projection radius needs only a finite initial segment of the actual scalar coefficients. -/

namespace TargetThinOrders
noncomputable section
open Paper Matrix MeasureTheory TargetThinGluino TargetThinNull TargetThinAnnihilator
open scoped Matrix.Norms.L2Operator ComplexOrder
open TargetThinPolynomials TargetThinVolume TargetReconstruction Filter Topology
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {X : RawArray p K Z} {m : ℕ} {c : SU2 → ℝ} {β' : ℕ → ℕ → ℝ}
  {F : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {ι : Bare →ₗ[ℂ] X.R}
open TargetGenerationWords

theorem finite_compare (hc : IsCutoff c) (hd : 0 < p m)
    (hk : Tendsto (fun n => (K m n : ℝ)) atTop atTop)
    (aX : IsBare X F ι) (h : localSpan F)
    (hZ : ∀ l k, slow (fun n => (K m n : ℝ)) (fun n => Z m n l k))
    (hf : observed (fun n => (K m n : ℝ)) m F)
    (w : Word X.R) :
    ∃ t₀ q : ℕ, ∀ t ≥ t₀,
      (∀ j ≤ (q + populationCap t w)/2 + 1, scalar c K β' m j) →
      ∀ δ : ℝ, 0 < δ → Apart (p m) δ w →
      ∀ θ : ℝ, θ < rate * (δ / (2 * p m)) →
        ∀ᶠ n in atTop, ‖projected X c β' m n t w - X.value c β' m n w‖ ≤
          Real.exp (-θ * K m n) := by
  obtain ⟨t₀,q,H⟩ := contact (β' := β') hc hd hk aX h hZ hf w
  exact ⟨t₀,q,fun t ht hq => H t ht (from_orders hc hk hq)⟩

theorem scalar_array (hc : IsCutoff c) (hd : ∀ m, 0 < p m)
    (hk : ∀ m, Tendsto (fun n => (K m n : ℝ)) atTop atTop)
    (aX : IsBare X F ι) (h : localSpan F)
    (hZ : ∀ m l k, slow (fun n => (K m n : ℝ)) (fun n => Z m n l k))
    (hf : ∀ m, observed (fun n => (K m n : ℝ)) m F)
    (hp : ∀ m j, scalar c K β' m j)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (S : ℕ → Word X.R → ℂ) :
    (X.Bounded c β' ↔ ∀ m (w : Word X.R), Separate (p m) w →
      ∀ᶠ t in atTop, ∃ B : ℝ, ∀ᶠ n in atTop, ‖projected X c β' m n t w‖ ≤ B) ∧
    (X.CutoffLimit c β' φ S ↔ ∀ m (w : Word X.R), Separate (p m) w →
      ∀ᶠ t in atTop, Tendsto (fun n => projected X c β' m (φ n) t w)
        atTop (𝓝 (S m w))) := by
  have hβ := fun m => (centered_iff hc (hk m)).mpr (hp m)
  exact ⟨bounded_iff hc hd hk aX h hZ hf hβ, cutoff_iff hc hd hk aX h hZ hf hβ hφ S⟩

end
end TargetThinOrders

#print axioms TargetThinOrders.finite_compare
#print axioms TargetThinOrders.scalar_array
