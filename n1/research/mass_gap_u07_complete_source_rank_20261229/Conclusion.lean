import VacuumRank.Center
import VacuumRank.Charge
import VacuumRank.WeightedLimit
import VacuumRank.Separation
import VacuumRank.Scale
import VacuumRank.Singular

/-! A single end-to-end implication for varying finite lattices.
The moment and projected tail hypotheses are the analytic inputs in
moments.md and transfer.md. It neither constructs a measure nor changes
the definition of the physical source. -/

namespace VacuumRank
open Matrix MeasureTheory Filter
open scoped Topology

/-- Witness at one cutoff and one even complete subset. The event may
be that of the original band or a common approximate response. -/
structure TestAt (p c b e : ℝ) where
  samples : Type
  [measurable : MeasurableSpace samples]
  law : @Measure samples measurable
  [finite : @IsFiniteMeasure samples measurable law]
  outputs : ℕ
  slots : ℕ
  cap : ℕ
  correction : ℕ
  F : samples → Matrix (Fin outputs) (Fin slots) ℂ
  G : samples → Matrix (Fin outputs) (Fin slots) ℂ
  E : samples → Matrix (Fin slots) (Fin slots) ℂ
  K : samples → Matrix (Fin slots) (Fin slots) ℂ
  T : samples → Matrix (Fin slots) (Fin slots) ℂ
  C : samples → Matrix (Fin slots) (Fin slots) ℂ
  Z : samples → Matrix (Fin outputs) (Fin outputs) ℂ
  μ : ℂ
  δ : samples → ℝ
  event : MeasurableSet {x | (E x).rank ≤ cap}
  weight : p = law.real {x | (E x).rank ≤ cap}
  mean : c ≤ ‖μ‖
  variance : Integrable (fun x => ‖(Z x).trace-μ‖^2) law
  quadratic : Integrable (fun x => mass (Z x)) law
  tail : Integrable δ law
  moment : (∫ x, ‖(Z x).trace-μ‖^2 ∂law) +
    (((2*correction+cap:ℕ):ℝ)+1) * (∫ x, mass (Z x) ∂law) ≤ b
  residual : (outputs:ℝ)^2 * (∫ x, δ x ∂law) ≤ e
  geometry : ∀ᵐ x ∂law, 0 ≤ δ x ∧
    Z x = F x * T x * C x * (G x)ᵀ ∧ (K x - T x).rank ≤ correction ∧
    ∀ P Q : Matrix (Fin outputs) (Fin outputs) ℂ,
      (∀ i j, ‖P i j‖ ≤ 1) → (∀ i j, ‖Q i j‖ ≤ 1) →
      P * F x * K x = P * F x * T x → Q * G x * K x = Q * G x * T x →
      ∀ i j, ‖((P * F x) * (1-E x : Matrix (Fin slots) (Fin slots) ℂ) *
        K x * C x * (Q * G x)ᵀ : Matrix (Fin outputs) (Fin outputs) ℂ) i j‖ ≤ δ x

theorem one_cutoff {p c b e : ℝ} (W : TestAt p c b e) :
    c ≤ ‖W.μ‖ ∧ p * (‖W.μ‖^2/2) ≤ b + ‖W.μ‖*e := by
  letI := W.measurable
  letI := W.finite
  refine ⟨W.mean, ?_⟩
  conv => lhs; lhs; rw [W.weight]
  have h := conditioned_event W.F W.G W.E W.K W.T W.C W.Z W.μ W.cap W.correction W.δ
    W.event W.variance W.quadratic W.tail W.geometry
  rw [Fintype.card_fin, mul_assoc ‖W.μ‖] at h
  exact h.trans (add_le_add W.moment (mul_le_mul_of_nonneg_left W.residual (norm_nonneg _)))

/-- Full retained variation tends to zero on the low-rank event.
For a chosen accuracy, c,b are fixed across the remaining cutoffs.
Dimensions, reference means and the finite laws may vary. -/
theorem complete_source_rank {α : Type} [Fintype α] (odd : α → Prop)
    (p w : α → ℕ → ℝ) (V : ℕ → ℝ)
    (hp : ∀ i n, 0 ≤ p i n) (hv : ∀ n, 0 ≤ V n)
    (hd : ∀ n, V n ≤ ∑ i, p i n)
    (ho : ∀ i, odd i → (∀ n, p i n ≤ w i n) ∧ Tendsto (w i) atTop (𝓝 0))
    (he : ∀ i, ¬ odd i → ∀ ε : ℝ, 0 < ε →
      ∃ (c b : ℝ) (e : ℕ → ℝ), 0 < c ∧ 0 ≤ b ∧ 2*b/c^2 < ε ∧
        Tendsto e atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, 0 ≤ e n ∧ Nonempty (TestAt (p i n) c b (e n))) :
    Tendsto V atTop (𝓝 0) := by
  classical
  refine full_limit odd p w V hp hv hd ho ?_
  intro i hi ε hε
  obtain ⟨c,b,e,hc,hb,hε',ht,hw⟩ := he i hi ε hε
  let m : ℕ → ℝ := fun n =>
    if hn : Nonempty (TestAt (p i n) c b (e n)) then ‖(Classical.choice hn).μ‖ else 0
  refine ⟨c,b,m,e,hc,hb,hε',ht,?_⟩
  filter_upwards [hw] with n hn
  have h := one_cutoff (Classical.choice hn.2)
  simp only [m, dif_pos hn.2]
  exact ⟨h.1,hn.1,h.2⟩

end VacuumRank

#print axioms VacuumRank.TestAt
#print axioms VacuumRank.one_cutoff
#print axioms VacuumRank.complete_source_rank
