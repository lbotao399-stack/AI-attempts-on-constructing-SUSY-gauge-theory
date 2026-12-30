import XuGap.TransportIntegers
import XuGap.TransportDepth

/-! Any extension of a base probability by normalized draws. -/
noncomputable section
namespace XuGap.LocalIndex
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {base : Ω → X}
variable {L : ℕ → Level Ω} {n J : ℕ} {read : X → ℤ}


def signal (read : X → ℤ) (S : Finset ℤ) (x : X) : ℝ :=
  if read x ∈ S then 1 else 0

theorem marginal (hp : MeasurePreserving base μ ν)
    {g : X → ℝ} (hg : Integrable g ν) :
    (∫ x, g (base x) ∂μ) = ∫ y, g y ∂ν := by
  have hh : AEStronglyMeasurable g (Measure.map base μ) := by
    rw [hp.map_eq]
    exact hg.aestronglyMeasurable
  calc
    _ = ∫ y, g y ∂Measure.map base μ := (integral_map hp.aemeasurable hh).symm
    _ = _ := by rw [hp.map_eq]

theorem segment_mass [IsProbabilityMeasure μ] (hp : MeasurePreserving base μ ν)
    (hb : funded μ L (n+1))
    (hc : ∀ᵐ x ∂μ, chain L n x (read (base x)) J)
    (hg : Integrable (signal read (segment J)) ν) :
    1 - ∑ j ∈ Finset.range (n+1), debit (L j) ≤
      ∫ y, signal read (segment J) y ∂ν := by
  rw [← marginal hp hg]
  apply pay_indicator hb ((hp.integrable_comp hg.aestronglyMeasurable).mpr hg)
  filter_upwards [hc] with x h
  refine ⟨?_, fun hx => ?_⟩
  · simp only [Function.comp_apply, signal]
    split <;> norm_num
  · simp [signal,local_to_segment h hx]

theorem positive_mass [IsProbabilityMeasure μ] (hp : MeasurePreserving base μ ν)
    (hb : funded μ L (n+1))
    (hc : ∀ᵐ x ∂μ, chain L n x (read (base x)) J)
    (hg : Integrable (signal read (segment J)) ν)
    {p D r : ℝ} (hD : 0 ≤ D) (hr : 0 ≤ r) (h₁ : r < 1)
    (ht : ∀ j ∈ Finset.range (n+1), debit (L j) ≤ D * r^j)
    (hs : D ≤ (1-p)*(1-r)) :
    p ≤ ∫ y, signal read (segment J) y ∂ν :=
  (total_debit hD hr h₁ ht hs).trans (segment_mass hp hb hc hg)

#print axioms XuGap.LocalIndex.signal
#print axioms XuGap.LocalIndex.marginal
#print axioms XuGap.LocalIndex.segment_mass
#print axioms XuGap.LocalIndex.positive_mass

end XuGap.LocalIndex
end
