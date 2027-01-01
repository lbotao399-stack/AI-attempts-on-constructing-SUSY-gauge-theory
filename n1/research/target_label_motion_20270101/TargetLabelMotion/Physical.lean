import TargetLabelMotion.Energy
import TargetLabelMotion.Supply

/-! Directly reduce the energy clause, leaving the bare array and both
chosen subsequences unchanged. In the reverse direction the only additional
thinning is inside the period limit of the very same W. -/

namespace TargetLabelMotion
open Matrix Complex TargetReconstruction Paper
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology SchwartzMap

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}

variable {e : ℕ → ℝ}

theorem energy_iff (X : RawArray p N Z) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (sign : ∀ ε > 0, ∀ᶠ i in atTop, -e i ≤ ε) :
    (∀ (φ ψ : ℕ → ℕ) (S : ℕ → Word X.R → ℂ) (W : Word X.R → ℂ),
     StrictMono φ → StrictMono ψ → X.CutoffLimit c β φ S → PeriodLimit ψ S W →
     ∃ (ℓ : ℝ) (t : ℕ → ℕ), StrictMono t ∧
       Tendsto (fun i => e (ψ (t i))) atTop (𝓝 ℓ) ∧ (ℓ ≤ 0 → Nonempty (LimitData X W))) ↔
    (∀ (φ ψ : ℕ → ℕ) (S : ℕ → Word X.R → ℂ) (W : Word X.R → ℂ),
     StrictMono φ → StrictMono ψ → X.CutoffLimit c β φ S → PeriodLimit ψ S W →
     (∃ A, ∃ᶠ i in atTop, e (ψ i) ≤ A) ∧
     (Tendsto (fun i => e (ψ i)) atTop (𝓝 0) → Nonempty (LimitData X W))) := by
  constructor
  · intro ha φ ψ S W hφ hψ hS hW
    obtain ⟨ℓ,t,ht,hL,h⟩ := ha φ ψ S W hφ hψ hS hW
    exact ⟨energy_cap ht hL,fun z => h (tendsto_nhds_unique hL (z.comp ht.tendsto_atTop)).le⟩
  · intro ha φ ψ S W hφ hψ hS hW
    obtain ⟨ℓ,t,ht,hL,hn⟩ := finite_cluster sign hψ (ha φ ψ S W hφ hψ hS hW).1
    refine ⟨ℓ,t,ht,hL,fun h => ?_⟩
    have hw : PeriodLimit (ψ ∘ t) S W := fun w e => (hW w e).comp ht.tendsto_atTop
    exact (ha φ (ψ ∘ t) S W hφ (hψ.comp ht) hS hw).2 (le_antisymm h hn ▸ hL)

theorem scheduled {P : Energy.Schedules} {x B : ℝ} {k m : ℕ → ℕ} {H r : ℕ → ℝ}
    (E : P.Estimates) (hx : x ∈ P.model.window)
    (hk : StrictMono k) (hm : StrictMono m)
    (seen : ∀ i, P.model.Seen x (m i) k (H i) (r i))
    (bound : ∀ i, H i ≤ B)
    (en : ∀ i, Tendsto (fun j => P.model.en (m i) (k j) x) atTop (𝓝 (e i)))
    (X : RawArray (fun i => P.p (m i)) (fun i j => P.n 0 (m i) (k j)) Z) :
    (∀ (φ ψ : ℕ → ℕ) (S : ℕ → Word X.R → ℂ) (W : Word X.R → ℂ),
     StrictMono φ → StrictMono ψ → X.CutoffLimit P.c (fun i j => (P.b 0 (m i) (k j) x).re) φ S → PeriodLimit ψ S W →
     ∃ (ℓ : ℝ) (t : ℕ → ℕ), StrictMono t ∧
       Tendsto (fun i => e (ψ (t i))) atTop (𝓝 ℓ) ∧ (ℓ ≤ 0 → Nonempty (LimitData X W))) ↔
    (∀ (φ ψ : ℕ → ℕ) (S : ℕ → Word X.R → ℂ) (W : Word X.R → ℂ),
     StrictMono φ → StrictMono ψ → X.CutoffLimit P.c (fun i j => (P.b 0 (m i) (k j) x).re) φ S → PeriodLimit ψ S W →
     (∃ A, ∃ᶠ i in atTop, e (ψ i) ≤ A) ∧
     (Tendsto (fun i => e (ψ i)) atTop (𝓝 0) → Nonempty (LimitData X W))) :=
  energy_iff X P.c _ (selected_sign E hx hk hm seen bound en)

end
end TargetLabelMotion

#print axioms TargetLabelMotion.energy_iff
#print axioms TargetLabelMotion.scheduled
