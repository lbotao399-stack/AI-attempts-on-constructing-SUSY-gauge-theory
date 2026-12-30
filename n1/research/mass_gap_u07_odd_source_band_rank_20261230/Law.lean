import ParityRank.Approximate
import VacuumRank.FiniteLaw

/-! Small-rank and approximation estimates on one finite measure, with no division by its mass. -/
noncomputable section
namespace ParityRank
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset PairObserver MeasureTheory
open scoped Matrix.L2OpNorm
variable {α ι Ω : Type} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
  [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
  {F G : Ω → Matrix α ι ℂ} {K T L E H X : Ω → Matrix ι ι ℂ}
  {h r : ℕ} {u j m : ℝ} {μ : ℂ} {b δ : Ω → ℝ}

structure Reading (F G : Ω → Matrix α ι ℂ) (K T L E H X : Ω → Matrix ι ι ℂ)
    (h : ℕ) (u j m : ℝ) (μ : ℂ) (b δ : Ω → ℝ) (ν : Measure Ω) : Prop where
  radius : u ≤ j*m
  variance : Integrable (fun x => ‖trace (F x*T x*(G x)ᴴ) - μ‖^2) ν
  price : Integrable b ν
  error : Integrable δ ν
  data : ∀ᵐ x ∂ν,
    Cut (F x) (G x) (K x) (L x) (E x) (H x) (X x) u ∧
    (K x - T x).rank ≤ h ∧
    size (F x*T x*(G x)ᴴ) ≤ b x ∧
    m^2 * (size (F x*T x) * size (G x*T x)) ≤ b x ∧
    ∀ P : Matrix α α ℂ, ‖P‖ ≤ 1 → ‖trace (P*(F x*H x*K x*(G x)ᴴ))‖ ≤ δ x

variable (A : Reading F G K T L E H X h u j m μ b δ ν)
include A

theorem Reading.estimate {B : Set Ω} (hB : MeasurableSet B)
    (he : ∀ᵐ x ∂ν, x ∈ B → approximable (F x*E x*K x*(G x)ᴴ) r (‖μ‖/2)) :
    ν.real B * (‖μ‖^2/16) ≤
      (∫ x, ‖trace (F x*T x*(G x)ᴴ)-μ‖^2 ∂ν) +
      (((2*h+r : ℕ) : ℝ)+j^2) * (∫ x, b x ∂ν) + ‖μ‖ * ∫ x, δ x ∂ν := by
  apply VacuumRank.pay_event hB A.variance A.price A.error
  filter_upwards [A.data,he] with x hx hh
  obtain ⟨hc,hk,hz,hb,hd⟩ := hx
  by_cases h₁ : x ∈ B
  · rw [Set.indicator_of_mem h₁]
    exact hc.price hk hz A.radius hb (hh h₁) hd
  · rw [Set.indicator_of_not_mem h₁]
    have h₂ : 0 ≤ b x := (size_nonneg _).trans hz
    have h₃ : 0 ≤ δ x := (norm_nonneg _).trans (hd 0 (by simp))
    positivity

theorem Reading.band (hB : MeasurableSet {x | (E x).rank ≤ r}) :
    ν.real {x | (E x).rank ≤ r} * (‖μ‖^2/16) ≤
      (∫ x, ‖trace (F x*T x*(G x)ᴴ)-μ‖^2 ∂ν) +
      (((2*h+r : ℕ) : ℝ)+j^2) * (∫ x, b x ∂ν) + ‖μ‖ * ∫ x, δ x ∂ν :=
  A.estimate hB (Filter.Eventually.of_forall fun _ hr => exact_band hr _ _ _ (by positivity))

#print axioms ParityRank.Reading
#print axioms ParityRank.Reading.estimate
#print axioms ParityRank.Reading.band

end ParityRank
end
