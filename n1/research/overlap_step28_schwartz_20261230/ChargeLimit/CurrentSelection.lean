import ChargeLimit.SourceRows
import ChargeLimit.VacuumSelection

/-! All schedules retain one common sequence of periods, also
after the actual separated-current measurements are extracted. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace ChargeLimit.VacuumSign
variable {i j u v : ℕ → ℕ}
open ChargeLimit.Selection
variable {a b x ρ lo hi η K M : ℝ} {m : ℕ}
variable {B : ℕ → ℕ → Box a b} {A : ℕ → ℕ → ℝ → Prop} {V : Rows}
variable {l : ℕ → ℕ → ℕ}

def snapshots (V : Rows) (x : ℝ) (i l : ℕ → ℕ) : ℕ → Measurements :=
  fun n => V (i n) (l (i n)) x

def energies (B : ℕ → ℕ → Box a b) (x : ℝ) (i l : ℕ → ℕ) : ℕ → ℝ :=
  fun n => (B (i n) (l (i n))).energy x

def Joint (B : ℕ → ℕ → Box a b) (A : ℕ → ℕ → ℝ → Prop)
    (V : Rows) (x : ℝ) (l : ℕ → ℕ → ℕ) : Prop :=
  x ∈ Ioc a b ∧ (∀ i k, A i k x) ∧ ∃ i : ℕ → ℕ, StrictMono i ∧ ∀ j,
    Selected B x i (l j) ∧ Extracted (snapshots V x i (l j)) (energies B x i (l j))

namespace Sources
variable (h : Sources B A V)
include h

theorem joint (hc : Common B A x l) : Joint B A V x l := by
  obtain ⟨hx,ha,i,hi,hs⟩ := hc
  let G (j : ℕ) (σ : ℕ → ℕ) :=
    Extracted (snapshots V x i (l j) ∘ σ) (energies B x i (l j) ∘ σ)
  have hav (j : ℕ) (u : Run) : ∃ v : Run, G j (u.val ∘ v.val) := by
    have hp := (hs j).further u.property
    have hb : ∃ R, ∀ n, (B ((i ∘ u.val) n) (l j ((i ∘ u.val) n))).deficit x ≤ R := by
      obtain ⟨C,_,hC⟩ := hp
      exact ⟨C,fun n => (hC n).1⟩
    obtain ⟨v,hv,ht⟩ := h (i ∘ u.val) (l j ∘ i ∘ u.val) (fun _ => x) (hi.comp u.property)
      (fun _ => ⟨hx,ha _ _⟩) hb 0 hp.energy
    exact ⟨⟨v,hv⟩,ht⟩
  obtain ⟨τ,hτ,ht⟩ := diagonal_runs G hav (fun _ _ _ hd hu => Extracted.retain hu hd)
  exact ⟨hx,ha,i ∘ τ,hi.comp hτ,fun j => ⟨(hs j).further hτ,ht j⟩⟩

theorem select (p : Matching B m ρ lo hi) (d : Deficit B A η K M) (l : ℕ → ℕ → ℕ) :
    ∀ᵐ x ∂volume.restrict (Ioc a b), Joint B A V x l :=
  (p.select d h.sign l).mono fun _ hc => h.joint hc

theorem choose (p : Matching B m ρ lo hi) (d : Deficit B A η K M) (l : ℕ → ℕ → ℕ) :
    ∃ x, Joint B A V x l := by
  obtain ⟨x,hx⟩ := p.choose d h.sign l
  exact ⟨x,h.joint hx⟩

end Sources
end ChargeLimit.VacuumSign
