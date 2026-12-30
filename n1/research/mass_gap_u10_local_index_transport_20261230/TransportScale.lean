import XuGap.TransportRate
import XuGap.TransportSegment

/-! Explicit all-scale local sufficient estimates for half of a fixed window. -/
noncomputable section
namespace XuGap.LocalIndex
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}


structure Tests (μ : Measure Ω) (L : ℕ → Level Ω) (n : ℕ) where
  sites : ℝ
  start : ℝ
  step : ℝ
  sizes : ℕ → ℝ
  sites_nonneg : 0 ≤ sites
  step_pos : 0 < step
  base_cost : sites * Real.exp (-(1/4*start)) ≤
    (1-1/2)*(1-Real.exp (-(1/4*step)))
  increase : ∀ j ∈ Finset.range (n+1), start + (j:ℝ)*step ≤ sizes j
  local_price : ∀ j ∈ Finset.range (n+1), Receipt μ (L j) sites (sizes j)

variable {L : ℕ → Level Ω} {n : ℕ}

theorem levels_funded (h : Tests μ L n) : funded μ L (n+1) :=
  fun j hj => receipt_bill (h.local_price j hj)

theorem half_mass [IsProbabilityMeasure μ]
    {X : Type*} [MeasurableSpace X] {ν : Measure X} {base : Ω → X}
    {read : X → ℤ} {J : ℕ}
    (hp : MeasurePreserving base μ ν)
    (h : Tests μ L n)
    (hc : ∀ᵐ x ∂μ, chain L n x (read (base x)) J)
    (hg : Integrable (signal read (segment J)) ν) :
    1/2 ≤ ∫ y, signal read (segment J) y ∂ν := by
  have h₁ : Real.exp (-(1/4*h.step)) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith only [h.step_pos])
  exact positive_mass hp (levels_funded h) hc hg
    (mul_nonneg h.sites_nonneg (Real.exp_pos _).le) (Real.exp_pos _).le h₁
    (fun j hj => receipt_debit (h.local_price j hj) h.sites_nonneg (h.increase j hj))
    h.base_cost

#print axioms XuGap.LocalIndex.Tests
#print axioms XuGap.LocalIndex.levels_funded
#print axioms XuGap.LocalIndex.half_mass

end XuGap.LocalIndex
end
