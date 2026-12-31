import ChargeLimit.PeriodFull

/-! Supply for individual period sequences. There is no
simultaneous convergence or agreement among different
ultraviolet offsets required here. -/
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

abbrev History (D : Type) [AddCommGroup D] [Module ℂ D] (α : ℕ → Type) :=
  ℕ → ℕ → ℝ → Frame D α

def counters (H : History D α) : VacuumSign.Rows :=
  fun i k x => (H i k x).meter

def row (H : History D α) (x : ℝ) (i l : ℕ → ℕ) : Series D α :=
  fun n => H (i n) (l (i n)) x

structure Supply (B : ℕ → ℕ → Box a b) (A : ℕ → ℕ → ℝ → Prop)
    (P : Setup D) (H : History D α) : Prop where
  current : Sources B A (counters H)
  upper : Upper B A (counters H)
  bounds : ∀ x ∈ Ioc a b, (∀ i k, A i k x) → ∀ i l, StrictMono i → Selected B x i l →
    Bounds P (row H x i l)
  tests : ∀ x ∈ Ioc a b, (∀ i k, A i k x) → ∀ i l, StrictMono i → Selected B x i l →
    ∃ j : ℕ → ℕ, StrictMono j ∧
      MeasuredTests P (row H x (i ∘ j) l) (energies B x (i ∘ j) l)

variable {H : History D α}

namespace Supply
variable (h : Supply B A P H) (hx : x ∈ Ioc a b) (ha : ∀ i k, A i k x)
    (hi : StrictMono i) (hs : Selected B x i l)
include h hx ha hi hs

lemma cap : ∃ C : ℝ, ∀ᶠ n in atTop, (meters (row H x i l) n).coeff ≤ C := by
  obtain ⟨R,_,hr⟩ := hs
  obtain ⟨C,hC⟩ := h.upper R
  refine ⟨C,?_⟩
  filter_upwards [hi.tendsto_atTop.eventually hC] with n hn
  exact hn _ x hx (ha _ _) (hr n).1

variable [∀ n, Countable (α n)]

lemma extract : ∃ j : ℕ → ℕ, StrictMono j ∧
    Certified P (row H x (i ∘ j) l) (energies B x (i ∘ j) l) :=
  (h.bounds x hx ha i l hi hs).refine (E := energies B x i l)
    hs.energy (h.cap hx ha hi hs) (fun u hu => h.tests x hx ha (i ∘ u) l (hi.comp hu) (hs.further hu))

theorem clusters : Clusters P (row H x i l) (energies B x i l) := by
  intro u
  obtain ⟨j,hj,hh⟩ := h.extract hx ha (hi.comp u.property) (hs.further u.property)
  exact ⟨⟨j,hj⟩,hh⟩

theorem full : Asymptotic P (row H x i l) := (h.clusters hx ha hi hs).full

end Supply
end ChargeLimit.Heat.Period
