import ChargeLimit.GapInsertion
import ChargeLimit.GapCovariance
import ChargeLimit.FlatBands

/-! From the measured current and flat local tests to the
separated Ward identities and the full four-component cone test. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat.Gaps
open Complex Flux
variable {D : Type} [AddCommGroup D] [Module ℂ D]
variable {G : Entries D} {S : ℝ → Three → D → D} {t r : ℝ}
variable {q : Action D} {χ : Fin 3} {x y : D} {i : Fin 2} {L : Submodule ℂ D}
open VacuumSign
variable {W : Legs D} {R : Readings} {N : ℕ} {g₄ : Current} {P : ℝ → ℝ}
variable {Y : ℕ → Measurements} {E : ℕ → ℝ} {C M : ℝ}

def Slabs (R : Readings) (N : ℕ) (g₄ : Current) : Prop :=
  ∀ n, ∀ f ∈ R n, ∀ X : Tuple4 n, Function.Injective X → ∀ t : ℝ, (∀ i, X i 3 = t) →
    Flat.Components N g₄ (f X)

structure Data (G : Entries D) (S : ℝ → Three → D → D) (q : Action D) (χ : Fin 3)
    (W : Legs D) (R : Readings) (N : ℕ) (g₄ : Current) (P : ℝ → ℝ) : Prop where
  sides : Flat.CurrentSides N P
  slabs : Slabs R N g₄
  regular : Separate R
  reorder : Permutes R
  turn : Turns R χ
  calculus : Calculus G S q χ
  grade : W.Grading q χ
  commute : Commute q χ
  join : Join G S q W (family R χ)
  insert : Insert G S q χ W (family R χ)

structure Laws (G : Entries D) (S : ℝ → Three → D → D) (q : Action D) (R : Readings) : Prop where
  ward : DistinctZero R
  reflected : MatesOn G S q ⊤
  pauli : PauliTest G S
  words : EuclideanWords G S

namespace Data
variable (d : Data G S q χ W R N g₄ P)
include d

lemma system : System G S q χ W (family R χ) :=
  d.insert.system d.calculus d.commute d.grade d.join

theorem slice (h : Measured Y E g₄ P N C M) (hz : flux g₄ P = 0) : SliceZero R :=
  fun n f hf X hx t ht => (d.slabs n f hf X hx t ht).vanish h hz d.sides

theorem laws (h : Measured Y E g₄ P N C M) (hz : flux g₄ P = 0) : Laws G S q R := by
  have p := d.turn.plane (d.slice h hz)
  exact ⟨(d.system.ward p).distinct d.regular d.reorder,d.system.mates p,
    d.system.pauli p,d.system.words p⟩

theorem selected (h : Measured Y E g₄ P N C M)
    (he : Tendsto E atTop (𝓝 0)) (hc : ∃ K : ℝ, ∀ᶠ i in atTop, (Y i).coeff ≤ K) :
    Laws G S q R := d.laws h (h.zero he hc)

end Data
end ChargeLimit.Heat.Gaps
