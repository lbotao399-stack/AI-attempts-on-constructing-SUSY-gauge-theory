import ChargeLimit.PeriodSources

/-! One real displacement and one sequence of periods across
all schedules. Limits may still depend on the schedule. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace ChargeLimit.Heat.Period
open VacuumSign
open Gaps
variable {D : Type} [AddCommGroup D] [Module ℂ D] {α : ℕ → Type}
variable {P : Setup D} {V : Series D α} {G : Entries D} {f : Table α}
variable {i u v : ℕ → ℕ} {E : ℕ → ℝ}
open ChargeLimit.Selection
variable {a b x ρ lo high η K T : ℝ} {m : ℕ}
variable {B : ℕ → ℕ → Box a b} {A : ℕ → ℕ → ℝ → Prop}
variable {l : ℕ → ℕ} {s : ℕ → ℕ → ℕ}
variable {H : History D α}

def Synchronized (B : ℕ → ℕ → Box a b) (A : ℕ → ℕ → ℝ → Prop)
    (P : Setup D) (H : History D α) (x : ℝ) (s : ℕ → ℕ → ℕ) :=
  x ∈ Ioc a b ∧ (∀ i k, A i k x) ∧ ∃ i : ℕ → ℕ, StrictMono i ∧ ∀ j,
    Selected B x i (s j) ∧ Certified P (row H x i (s j)) (energies B x i (s j)) ∧
    Asymptotic P (row H x i (s j))

namespace Supply
variable [∀ n, Countable (α n)] (h : Supply B A P H)
include h

theorem synchronize (hc : Common B A x s) : Synchronized B A P H x s := by
  obtain ⟨hx,ha,i,hi,hs⟩ := hc
  let R (j : ℕ) (u : ℕ → ℕ) :=
    Certified P (row H x i (s j) ∘ u) (energies B x i (s j) ∘ u)
  have hav (j : ℕ) (u : Run) : ∃ v : Run, R j (u.val ∘ v.val) :=
    h.clusters hx ha hi (hs j) u
  have keep (j : ℕ) (u v : ℕ → ℕ) (hu : Retains u v) (hr : R j u) : R j v :=
    Certified.retain (V := row H x i (s j)) (E := energies B x i (s j)) hr hu
  obtain ⟨τ,hτ,ht⟩ := diagonal_runs R hav keep
  exact ⟨hx,ha,i ∘ τ,hi.comp hτ,fun j =>
    ⟨(hs j).further hτ,ht j,h.full hx ha (hi.comp hτ) ((hs j).further hτ)⟩⟩

theorem select (p : Matching B m ρ lo high) (d : Deficit B A η K T) (s : ℕ → ℕ → ℕ) :
    ∀ᵐ x ∂volume.restrict (Ioc a b), Synchronized B A P H x s :=
  (p.select d h.current.sign s).mono fun _ hc => h.synchronize hc

theorem choose (p : Matching B m ρ lo high) (d : Deficit B A η K T) (s : ℕ → ℕ → ℕ) :
    ∃ x, Synchronized B A P H x s := by
  obtain ⟨x,hx⟩ := p.choose d h.current.sign s
  exact ⟨x,h.synchronize hx⟩

end Supply

open ChargeLimit.Selection.Trial
variable [∀ n, Countable (α n)]
variable {R U : ℝ} {Z : ℕ → ℕ → Trial a b R U K}
variable (h : Supply (boxes Z) (domain Z) P H) (p : Matching (boxes Z) m ρ lo high)
include h p

theorem simultaneous_ae (s : ℕ → ℕ → ℕ) :
    ∀ᵐ x ∂volume.restrict (Ioc a b), Synchronized (boxes Z) (domain Z) P H x s :=
  h.select p (exponential Z) s

theorem simultaneous_exists (s : ℕ → ℕ → ℕ) :
    ∃ x, Synchronized (boxes Z) (domain Z) P H x s :=
  h.choose p (exponential Z) s

end ChargeLimit.Heat.Period
