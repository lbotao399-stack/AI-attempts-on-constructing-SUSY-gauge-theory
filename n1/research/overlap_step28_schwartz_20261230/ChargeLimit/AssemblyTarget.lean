import ChargeLimit.AssemblyVolume

/-! A single period sequence, a common inner threshold and
a fixed charged interacting law for each schedule. -/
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
variable {u v : ℕ → ℕ}
open ChargeLimit.Selection
variable {a b x η K T ρ lo high : ℝ} {m : ℕ} {i l : ℕ → ℕ} {s : ℕ → ℕ → ℕ}
variable {U : ℕ → ℕ → Box a b} {A : ℕ → ℕ → ℝ → Prop} {H : History D α}

variable {Q : Archive}

def Realized (U : ℕ → ℕ → Box a b) (A : ℕ → ℕ → ℝ → Prop)
    (P : Setup D) (H : History D α) (Q : Archive) (x : ℝ) (s : ℕ → ℕ → ℕ) :=
  x ∈ Ioc a b ∧ (∀ i k, A i k x) ∧ ∃ i : ℕ → ℕ, StrictMono i ∧
    (∀ j, Selected U x i (s j) ∧ Certified P (row H x i (s j)) (energies U x i (s j)) ∧
      Asymptotic P (row H x i (s j))) ∧
    ∃ M : ℕ → Ensemble,
      (∃ b : ℕ → ℕ, ∀ σ, Fine b σ → ∀ j, (M j).along (grid (level Q x (s j)) i) σ) ∧
      ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ j, (M j).along (grid (level Q x (s j)) i) (fun n => (n,u n))

theorem Achieved.realized (h : Achieved U A P H Q B x s) : Realized U A P H Q x s := by
  obtain ⟨hx,ha,i,hi,hp⟩ := h
  choose M hM using fun j => (hp j).2.1.ensemble
  have ht := Track.all hM
  exact ⟨hx,ha,i,hi,fun j => ⟨(hp j).1,(hp j).2.1.1,(hp j).2.2⟩,
    M,ht.threshold,ht.all_periods⟩

theorem Realized.construct (h : Realized U A P H Q x s) : Paper.SuperYangMills := by
  obtain ⟨_,_,i,_,_,M,_,u,_,ht⟩ := h
  exact (M 0).construct (ht 0)

namespace Inputs
variable [∀ n, Countable (α n)] (h : Inputs U A P H Q B)
    (p : Matching U m ρ lo high) (d : Deficit U A η K T)
include h p d

theorem realized_ae (s : ℕ → ℕ → ℕ) :
    ∀ᵐ x ∂volume.restrict (Ioc a b), Realized U A P H Q x s :=
  (p.select d h.supply.current.sign s).mono fun _ hc => (h.achieve hc).realized

theorem realize (s : ℕ → ℕ → ℕ) : ∃ x, Realized U A P H Q x s := by
  obtain ⟨x,hx⟩ := p.choose d h.supply.current.sign s
  exact ⟨x,(h.achieve hx).realized⟩

theorem construct : Paper.SuperYangMills := by
  obtain ⟨x,hx⟩ := h.realize p d (fun j _ => j)
  exact hx.construct

end Inputs

open ChargeLimit.Selection.Trial
variable [∀ n, Countable (α n)] {R W : ℝ} {F : ℕ → ℕ → Trial a b R W K}

structure TrialChecks (F : ℕ → ℕ → Trial a b R W K) (P : Setup D)
    (H : History D α) (Q : Archive) (B : TestFamily) : Prop where
  matchVolumes : ∃ m ρ lo high, Matching (boxes F) m ρ lo high
  inputs : Inputs (boxes F) (domain F) P H Q B

namespace TrialChecks
variable (h : TrialChecks F P H Q B)
include h

theorem realized_ae (s : ℕ → ℕ → ℕ) :
    ∀ᵐ x ∂volume.restrict (Ioc a b), Realized (boxes F) (domain F) P H Q x s := by
  obtain ⟨m,ρ,lo,high,p⟩ := h.matchVolumes
  exact h.inputs.realized_ae p (exponential F) s

theorem realize (s : ℕ → ℕ → ℕ) :
    ∃ x, Realized (boxes F) (domain F) P H Q x s := by
  obtain ⟨m,ρ,lo,high,p⟩ := h.matchVolumes
  exact h.inputs.realize p (exponential F) s

theorem construct : Paper.SuperYangMills := by
  obtain ⟨m,ρ,lo,high,p⟩ := h.matchVolumes
  exact h.inputs.construct p (exponential F)

end TrialChecks
end ChargeLimit.Heat.Assembly
