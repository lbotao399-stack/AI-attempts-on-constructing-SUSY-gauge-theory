import ChargeLimit.CurrentSelection
import ChargeLimit.ScalarSelection

/-! Passing the zero of the selected scalar energy to the actual
measured current. The upper cap can depend on the deficit sublevel. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace ChargeLimit.VacuumSign
variable {i j u v : ℕ → ℕ}
open ChargeLimit.Selection
variable {a b x ρ lo hi η K M : ℝ} {m : ℕ}
variable {B : ℕ → ℕ → Box a b} {A : ℕ → ℕ → ℝ → Prop} {V : Rows}
variable {l : ℕ → ℕ → ℕ}

def Upper (B : ℕ → ℕ → Box a b) (A : ℕ → ℕ → ℝ → Prop) (V : Rows) : Prop :=
  ∀ R : ℝ, ∃ K : ℝ, ∀ᶠ i in atTop, ∀ l x, x ∈ Ioc a b → A i l x →
    (B i l).deficit x ≤ R → (V i l x).coeff ≤ K

def Resolved (B : ℕ → ℕ → Box a b) (A : ℕ → ℕ → ℝ → Prop)
    (V : Rows) (x : ℝ) (l : ℕ → ℕ → ℕ) : Prop :=
  x ∈ Ioc a b ∧ (∀ i k, A i k x) ∧ ∃ i : ℕ → ℕ, StrictMono i ∧ ∀ j,
    Selected B x i (l j) ∧ ∃ g₄ P n C D,
      Measured (snapshots V x i (l j)) (energies B x i (l j)) g₄ P n C D ∧ flux g₄ P = 0

theorem Joint.resolve (h : Joint B A V x l) (p : Upper B A V) :
    Resolved B A V x l := by
  obtain ⟨hx,ha,i,hi,hs⟩ := h
  refine ⟨hx,ha,i,hi,fun j => ?_⟩
  obtain ⟨ht,g₄,P,n,C,D,hM⟩ := hs j
  refine ⟨ht,g₄,P,n,C,D,hM,hM.zero ht.energy ?_⟩
  obtain ⟨R,_,hr⟩ := ht
  obtain ⟨L,hl⟩ := p R
  refine ⟨L,?_⟩
  filter_upwards [hi.tendsto_atTop.eventually hl] with k hk
  exact hk _ x hx (ha _ _) (hr k).1

variable {R D : ℝ} {F : ℕ → ℕ → Trial a b R D K}
open ChargeLimit.Selection.Trial
variable (h : Sources (boxes F) (domain F) V)
  (p : Matching (boxes F) m ρ lo hi) (hu : Upper (boxes F) (domain F) V)
include h p hu

theorem Sources.resolved (l : ℕ → ℕ → ℕ) :
    ∀ᵐ x ∂volume.restrict (Ioc a b), Resolved (boxes F) (domain F) V x l :=
  (h.select p (exponential F) l).mono fun _ hx => hx.resolve hu

theorem Sources.zero (l : ℕ → ℕ → ℕ) :
    ∃ x, Resolved (boxes F) (domain F) V x l := by
  obtain ⟨x,hx⟩ := h.choose p (exponential F) l
  exact ⟨x,hx.resolve hu⟩

end ChargeLimit.VacuumSign
