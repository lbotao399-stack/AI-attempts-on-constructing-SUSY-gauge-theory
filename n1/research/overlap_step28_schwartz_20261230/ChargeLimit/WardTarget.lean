import ChargeLimit.WardAssembly

/-! Construction from the signed breaking and two single-action
tests, keeping all volume, charge and interaction conclusions. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat.Assembly
open GNS Physical Ordered Coordinates Reconstruction
variable {D : Type} [AddCommGroup D] [Module ℂ D] {α : ℕ → Type}
variable {Z : Grid} {z y w : ℂ} {B : TestFamily} {σ : ℕ → Stage}
open Period
variable {P : Setup D} {V : Series D α} {G : Entries D} {f : Period.Table α} {E : ℕ → ℝ}
open VacuumSign
open ChargeLimit.Selection
variable {a b x η K T ρ lo high : ℝ} {m : ℕ} {i l : ℕ → ℕ} {s : ℕ → ℕ → ℕ}
variable {H : History D α} {Q : Archive}
open ChargeLimit.Selection.Trial
variable {R W : ℝ} {F : ℕ → ℕ → Trial a b R W K}

structure MicroTrials (F : ℕ → ℕ → Trial a b R W K) (P : Setup D)
    (H : History D α) (Q : Archive) (B : TestFamily) : Prop where
  matchVolumes : ∃ m ρ lo high, Matching (boxes F) m ρ lo high
  supply : Supply (boxes F) (domain F) P H
  fit : ∀ x ∈ Ioc a b, (∀ i k, domain F i k x) → ∀ i l, StrictMono i →
    Selected (boxes F) x i l → ∃ j : ℕ → ℕ, StrictMono j ∧
      MicroFit (grid (level Q x l) (i ∘ j)) P (row H x (i ∘ j) l) B

theorem micro_iff : MicroTrials F P H Q B ↔ TrialChecks F P H Q B := by
  constructor
  · intro h
    refine ⟨h.matchVolumes,h.supply,?_⟩
    simpa only [micro_fit] using h.fit
  intro h
  refine ⟨h.matchVolumes,h.inputs.supply,?_⟩
  simpa only [micro_fit] using h.inputs.fit

namespace MicroTrials
variable [∀ n, Countable (α n)] (h : MicroTrials F P H Q B)
include h

theorem realized_ae (s : ℕ → ℕ → ℕ) :
    ∀ᵐ x ∂volume.restrict (Ioc a b), Realized (boxes F) (domain F) P H Q x s :=
  (micro_iff.mp h).realized_ae s

theorem realize (s : ℕ → ℕ → ℕ) :
    ∃ x, Realized (boxes F) (domain F) P H Q x s :=
  (micro_iff.mp h).realize s

theorem construct : Paper.SuperYangMills :=
  (micro_iff.mp h).construct

end MicroTrials
end ChargeLimit.Heat.Assembly
