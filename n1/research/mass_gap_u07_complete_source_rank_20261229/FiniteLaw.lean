import VacuumRank.Eliminate
import VacuumRank.Vacuum

/-! A small-rank estimate in finite measure. The scalar μ is the vacuum
mean. It need not be the mean under the measure being bounded. -/

namespace VacuumRank

open MeasureTheory Matrix
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]

theorem pay_event {A : Set Ω} (hA : MeasurableSet A)
    {v b d : Ω → ℝ} (hv : Integrable v ν) (hb : Integrable b ν) (hd : Integrable d ν)
    (q r e : ℝ) (h : ∀ᵐ x ∂ν, A.indicator (fun _ => q) x ≤ v x + r*b x + e*d x) :
    ν.real A * q ≤ (∫ x, v x ∂ν) + r*(∫ x, b x ∂ν) + e*(∫ x, d x ∂ν) := by
  have hi : Integrable (fun x => v x + r * b x) ν := hv.add (hb.const_mul r)
  have ht := integral_mono_ae ((integrable_const q).indicator hA) (hi.add (hd.const_mul e)) h
  change (∫ x, A.indicator (fun _ => q) x ∂ν) ≤ (∫ x, v x + r*b x + e*d x ∂ν) at ht
  rw [integral_indicator_const _ hA, smul_eq_mul, integral_add hi (hd.const_mul e),
    integral_add hv (hb.const_mul r), integral_const_mul, integral_const_mul] at ht
  exact ht

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]

/-- Both sample-dependent projections have been eliminated here.
All integrated objects refer to the original law times one complete
subset. Null strata are handled by the a.e. premise. -/
theorem conditioned_event
    (F G : Ω → Matrix α ι ℂ) (E K T C : Ω → Matrix ι ι ℂ)
    (Z : Ω → Matrix α α ℂ) (μ : ℂ) (r h : ℕ) (δ : Ω → ℝ)
    (hA : MeasurableSet {x | (E x).rank ≤ r})
    (hv : Integrable (fun x => ‖(Z x).trace-μ‖^2) ν)
    (hb : Integrable (fun x => mass (Z x)) ν)
    (hd : Integrable δ ν)
    (hae : ∀ᵐ x ∂ν, 0 ≤ δ x ∧
      Z x = F x * T x * C x * (G x)ᵀ ∧ (K x - T x).rank ≤ h ∧
      ∀ P Q : Matrix α α ℂ, (∀ i j, ‖P i j‖ ≤ 1) → (∀ i j, ‖Q i j‖ ≤ 1) →
        P * F x * K x = P * F x * T x → Q * G x * K x = Q * G x * T x →
        ∀ i j : α, ‖((P * F x) * (1-E x : Matrix ι ι ℂ) * K x * C x *
          (Q * G x)ᵀ : Matrix α α ℂ) i j‖ ≤ δ x) :
    ν.real {x | (E x).rank ≤ r} * (‖μ‖^2/2) ≤
      (∫ x, ‖(Z x).trace-μ‖^2 ∂ν) + (((2*h+r:ℕ):ℝ)+1) * (∫ x, mass (Z x) ∂ν) +
      (‖μ‖ * (Fintype.card α:ℝ)^2) * ∫ x, δ x ∂ν := by
  apply pay_event hA hv hb hd
  filter_upwards [hae] with x hx
  obtain ⟨hn, hz, hr, hδ⟩ := hx
  by_cases he : (E x).rank ≤ r
  · rw [Set.indicator_of_mem (show x ∈ {x | (E x).rank ≤ r} from he), mul_assoc ‖μ‖]
    exact conditioned_trace (F x) (G x) (E x) (K x) (T x) (C x) (Z x) hz hr he μ hδ
  · simp only [Set.indicator, Set.mem_setOf_eq, if_neg he]
    have hm : 0 ≤ mass (Z x) := by unfold mass; positivity
    positivity

end VacuumRank

#print axioms VacuumRank.pay_event
#print axioms VacuumRank.conditioned_event
