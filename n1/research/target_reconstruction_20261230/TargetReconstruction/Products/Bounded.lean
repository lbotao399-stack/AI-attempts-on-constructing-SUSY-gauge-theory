import TargetProductPeriods.PeriodProducts
import TargetReconstruction.Statements.ProductInputs
import TargetReconstruction.Statements.OneLattice

/-! The clause `bounded` of `LatticeLimit` from `ProductBounds`, the limits and `Euclidean`, by `lattice_of_products` of #2358 (Guo). -/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Set Paper
open scoped Topology SchwartzMap
noncomputable section

variable {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Field Field ℂ}

/-- `ProductBounds` passes to subsequences of the periods and of the cutoffs. -/
theorem ProductBounds.thin (h : ProductBounds c p N β Z) {φ ψ : ℕ → ℕ} (hφ : StrictMono φ) (hψ : StrictMono ψ) :
    ProductBounds c (fun m => p (ψ m)) (fun m n => N (ψ m) (φ n)) (fun m n => β (ψ m) (φ n)) (fun m n => Z (ψ m) (φ n)) := fun k l D hD hO => by
  obtain ⟨s, h⟩ := h k l D hD hO
  exact ⟨s, (hψ.tendsto_atTop.eventually h).mono fun m ⟨B, hB, h⟩ => ⟨B, hB, hφ.tendsto_atTop.eventually h⟩⟩

/-- With the definitions unfolded, `ProductBounds` is `ProductEstimates` of #2358. -/
theorem ProductBounds.estimates (h : ProductBounds c p N β Z) : UniformOrder.ProductEstimates c N (fun m n => p m / N m n) β Z := fun k l D hD => by
  obtain ⟨s, h⟩ := h k l D hD.compact fun y hy => hD.ordered fun i _ => hy i
  exact ⟨s, h.mono fun m ⟨B, hB, h⟩ => ⟨B, hB, h.mono fun n h u hu => h u hu⟩⟩

variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem ProductBounds.lattice (h : ProductBounds c p N β Z) {o : Ops V} {G : Points V} {j : (Field → ℂ) →ₗ[ℂ] V} (E : Euclidean o G)
    (cutoff : IsCutoff c) (period : ∀ m, 0 < p m) (periods : Tendsto p atTop atTop) (sites : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (coupling : ∀ m, Tendsto (β m) atTop atTop) (blocks : ∀ m n l l', ¬ (l.fermionic ↔ l'.fermionic) → Z m n l l' = 0)
    (converges : ∃ S : ℕ → ∀ k, (Fin k → Field) → 𝓢(Fin k → Space, ℂ) → ℂ,
      (∀ k l f, TimeOrdered f → ∀ᶠ m in atTop,
        Tendsto (fun n => latticeCorrelation (N := N m n) (p m / N m n) (β m n) c (Z m n) l f) atTop (𝓝 (S m k l f))) ∧
      ∀ k l f, TimeOrdered f → Tendsto (fun m => S m k l f) atTop
        (𝓝 (∫ y : Fin k → Space, f y * (∏ i, timeFactor (l i)) * G k y fun i => j (unit (l i))))) :
    LatticeLimit G j c N (fun m n => p m / N m n) β Z := by
  refine UniformOrder.lattice_of_products E ⟨cutoff, fun m n => div_pos (period m) (by exact_mod_cast (N m n).pos), fun m => (sites m).const_div_atTop (p m), coupling, fun r => ?_, blocks⟩ h.estimates ?_
  · refine (periods.eventually_ge_atTop r).mono fun m hm => Eventually.of_forall fun n => ?_
    have hN : (N m n : ℝ) ≠ 0 := by exact_mod_cast (N m n).ne_zero
    rwa [mul_div_cancel₀ _ hN]
  · obtain ⟨S, hi, ho⟩ := converges
    exact fun k l u hu => ⟨fun m => S m k l (Boundary.tensor u), hi _ _ _ hu.time, ho _ _ _ hu.time⟩

end
end TargetReconstruction
