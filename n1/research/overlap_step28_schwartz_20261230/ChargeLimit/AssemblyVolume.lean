import ChargeLimit.AssemblyRetain

/-! One fixed cutoff on the entire archive. At each sampled
displacement use the same period and offset for the measured
and microscopic data. Allow a separate refinement for the signed
comparisons even after the measured rows have been recovered. -/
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

structure Archive where
  c : SU2 → ℝ
  N : ℕ → ℕ → ℝ → ℕ → ℕ+
  a : ℕ → ℕ → ℝ → ℕ → ℝ
  β : ℕ → ℕ → ℝ → ℕ → ℝ
  Z : ℕ → ℕ → ℝ → ℕ → ArrayZ

def level (Q : Archive) (x : ℝ) (l : ℕ → ℕ) : Grid where
  c := Q.c
  N := fun p => Q.N p.1 (l p.1) x p.2
  a := fun p => Q.a p.1 (l p.1) x p.2
  β := fun p => Q.β p.1 (l p.1) x p.2
  Z := fun p => Q.Z p.1 (l p.1) x p.2

structure Inputs (U : ℕ → ℕ → Box a b) (A : ℕ → ℕ → ℝ → Prop)
    (P : Setup D) (H : History D α) (Q : Archive) (B : TestFamily) : Prop where
  supply : Supply U A P H
  fit : ∀ x ∈ Ioc a b, (∀ i k, A i k x) → ∀ i l, StrictMono i → Selected U x i l →
    ∃ j : ℕ → ℕ, StrictMono j ∧ Fit (grid (level Q x l) (i ∘ j)) P (row H x (i ∘ j) l) B

variable {Q : Archive}

def Achieved (U : ℕ → ℕ → Box a b) (A : ℕ → ℕ → ℝ → Prop)
    (P : Setup D) (H : History D α) (Q : Archive) (B : TestFamily)
    (x : ℝ) (s : ℕ → ℕ → ℕ) :=
  x ∈ Ioc a b ∧ (∀ i k, A i k x) ∧ ∃ i : ℕ → ℕ, StrictMono i ∧ ∀ j,
    Selected U x i (s j) ∧ Ready (grid (level Q x (s j)) i) P
      (row H x i (s j)) (energies U x i (s j)) B ∧ Asymptotic P (row H x i (s j))

namespace Inputs
variable [∀ n, Countable (α n)] (h : Inputs U A P H Q B)
include h

lemma prepare (hx : x ∈ Ioc a b) (ha : ∀ i k, A i k x) (hi : StrictMono i)
    (hs : Selected U x i l) :
    ∃ j : Run, Ready (grid (level Q x l) (i ∘ j.val)) P (row H x (i ∘ j.val) l)
      (energies U x (i ∘ j.val) l) B := by
  obtain ⟨u,hu,hc⟩ := h.supply.extract hx ha hi hs
  obtain ⟨v,hv,hf⟩ := h.fit x hx ha _ l (hi.comp hu) (hs.further hu)
  have hr : Retains id v := fun _ ht => hv.tendsto_atTop.eventually ht
  exact ⟨⟨u ∘ v,hu.comp hv⟩,
    Certified.retain (V := row H x (i ∘ u) l) (E := energies U x (i ∘ u) l) hc hr,hf⟩

theorem achieve (hc : Common U A x s) : Achieved U A P H Q B x s := by
  obtain ⟨hx,ha,i,hi,hs⟩ := hc
  let R (j : ℕ) (u : ℕ → ℕ) := Ready (grid (grid (level Q x (s j)) i) u) P
    (row H x i (s j) ∘ u) (energies U x i (s j) ∘ u) B
  have hav (j : ℕ) (u : Run) : ∃ v : Run, R j (u.val ∘ v.val) :=
    h.prepare hx ha (hi.comp u.property) ((hs j).further u.property)
  have keep (j : ℕ) (u v : ℕ → ℕ) (hr : Retains u v) (hu : R j u) : R j v :=
    Ready.retain (Z := grid (level Q x (s j)) i) (V := row H x i (s j))
      (E := energies U x i (s j)) hu hr
  obtain ⟨τ,hτ,ht⟩ := diagonal_runs R hav keep
  exact ⟨hx,ha,i ∘ τ,hi.comp hτ,fun j =>
    ⟨(hs j).further hτ,ht j,h.supply.full hx ha (hi.comp hτ) ((hs j).further hτ)⟩⟩

end Inputs
end ChargeLimit.Heat.Assembly
