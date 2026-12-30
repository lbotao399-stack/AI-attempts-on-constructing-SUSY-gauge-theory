import ParityRank.Law
import ParityRank.Linear

/-! Linear payment of the inner part on the even law, leaving both endpoint rows in the old constraints. -/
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

def tailBill (F G : Ω → Matrix α ι ℂ) (T : Ω → Matrix ι ι ℂ)
    (u : ℝ) (δ : Ω → ℝ) (x : Ω) :=
  δ x + (u/2)*(size (F x*T x) + size (G x*T x))

theorem Reading.linear_cost (A : Reading F G K T L E H X h u j m μ b δ ν)
    (hu : 0 ≤ u) (ht : Integrable (tailBill F G T u δ) ν)
    {B : Set Ω} (hB : MeasurableSet B)
    (he : ∀ᵐ x ∂ν, x ∈ B → approximable (F x*E x*K x*(G x)ᴴ) r (‖μ‖/2)) :
    ν.real B * (‖μ‖^2/16) ≤
      (∫ x, ‖trace (F x*T x*(G x)ᴴ)-μ‖^2 ∂ν) +
      ((2*h+r : ℕ) : ℝ) * (∫ x, b x ∂ν) +
      ‖μ‖ * ∫ x, tailBill F G T u δ x ∂ν := by
  apply VacuumRank.pay_event hB A.variance A.price ht
  filter_upwards [A.data,he] with x hx hh
  obtain ⟨hc,hk,hz,_,hd⟩ := hx
  by_cases h₁ : x ∈ B
  · rw [Set.indicator_of_mem h₁]
    exact hc.linear hk hz (hh h₁) hd
  · rw [Set.indicator_of_not_mem h₁]
    have h₂ : 0 ≤ b x := (size_nonneg _).trans hz
    have h₃ : 0 ≤ δ x := (norm_nonneg _).trans (hd 0 (by simp))
    have h₄ := size_nonneg (F x*T x)
    have h₅ := size_nonneg (G x*T x)
    unfold tailBill
    positivity

#print axioms ParityRank.tailBill
#print axioms ParityRank.Reading.linear_cost

end ParityRank
end
