import ChargeLimit.MeasuredSign
import ChargeLimit.DiagonalRuns
import ChargeLimit.DeficitSign

/-! A hypothesis on fixed measured rows of boxes at bounded
deficit. Only one further extraction for each sequence is needed. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff
namespace ChargeLimit.VacuumSign
variable {s t L M : ℝ} {n m : ℕ} {f g : ℝ → ℝ}
variable {N : ℕ} {R B C D J : ℝ}
variable {χ ζ : Profile} {j : Current} {H : ℝ → ℝ}
variable {a b c e Φ : ℝ} {P : ℝ → ℝ}
variable {φ ψ : Profile} {g₄ : Current}
variable {α E : ℕ → ℝ}

variable {u v : ℕ → ℕ} {Y : ℕ → Measurements}

theorem Measured.retain (h : Measured (Y ∘ u) (E ∘ u) g₄ P n C D) (d : Retains u v) :
    Measured (Y ∘ v) (E ∘ v) g₄ P n C D where
  order := h.order
  inversion := h.inversion
  near := h.near
  far := h.far
  side := h.side
  positive := by
    obtain ⟨k,hk,ht⟩ := h.positive
    exact ⟨k,hk,d (fun i => k ≤ (Y i).coeff) ht⟩
  band a b ha hb := d.limit (fun i => (Y i).band a b) (h.band a b ha hb)
  ward a b ha hb := d.limit (fun i => (Y i).band a b + 2*(Y i).coeff*E i) (h.ward a b ha hb)
  gram R hr k hk := d.limit (fun i => (Y i).gram R k) (h.gram R hr k hk)
  error R hr k hk := d.limit (fun i => (Y i).error R k) (h.error R hr k hk)
  lower R hr k hk := d (fun i => -(Y i).error R k ≤ (Y i).gram R k) (h.lower R hr k hk)

def Extracted (Y : ℕ → Measurements) (E : ℕ → ℝ) : Prop :=
  ∃ g₄ P n C D, Measured Y E g₄ P n C D

lemma Extracted.retain (h : Extracted (Y ∘ u) (E ∘ u)) (d : Retains u v) :
    Extracted (Y ∘ v) (E ∘ v) := by
  obtain ⟨g₄,P,n,C,D,hm⟩ := h
  exact ⟨g₄,P,n,C,D,hm.retain d⟩

open ChargeLimit.Selection
abbrev Rows := ℕ → ℕ → ℝ → Measurements

def Sources (boxes : ℕ → ℕ → Box a b) (A : ℕ → ℕ → ℝ → Prop) (V : Rows) : Prop :=
  ∀ (i l : ℕ → ℕ) (x : ℕ → ℝ), StrictMono i →
    (∀ n, x n ∈ Ioc a b ∧ A (i n) (l n) (x n)) →
    (∃ R : ℝ, ∀ n, (boxes (i n) (l n)).deficit (x n) ≤ R) →
    ∀ c : ℝ, Tendsto (fun n => (boxes (i n) (l n)).energy (x n)) atTop (𝓝 c) →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
        Extracted (fun n => V (i (σ n)) (l (σ n)) (x (σ n)))
          (fun n => (boxes (i (σ n)) (l (σ n))).energy (x (σ n)))

theorem Sources.sign {boxes : ℕ → ℕ → Box a b} {A : ℕ → ℕ → ℝ → Prop} {V : Rows}
    (h : Sources boxes A V) : Sign boxes A := by
  intro i l x hi hx hr e he
  obtain ⟨σ,hσ,_,_,_,_,_,hp⟩ := h i l x hi hx hr e he
  exact hp.sign (he.comp hσ.tendsto_atTop)

end ChargeLimit.VacuumSign
