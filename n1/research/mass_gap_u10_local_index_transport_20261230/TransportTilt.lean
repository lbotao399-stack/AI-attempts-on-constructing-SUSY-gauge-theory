import XuGap.TransportDensity
import XuGap.TransportHolder
import XuGap.TransportSegment

/-! A Gaussian marginal suffices even when the remaining factors depend on it. -/
noncomputable section
namespace XuGap.LocalIndex
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open Real
variable {ι : Type*} [Fintype ι]

def logMoment (n : ℕ) := n * Real.log (√62) / (32/31)

theorem scaled_tilt (d z : ι → ℝ) (q : ℝ) :
    (tilt d z)^q = tilt (fun i => q*d i) z := by
  rw [tilt, ← Real.exp_mul, Finset.sum_mul,tilt]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem tilt_price (d : ι → ℝ) (hd : ∀ i, (32/31)*d i ≤ 61/62)
    {Z : Ω → (ι → ℝ)} (hp : MeasurePreserving Z μ (gaussian ι)) :
    allowance μ (fun x => tilt d (Z x)) (32/31) (logMoment (Fintype.card ι)) := by
  let k := fun i => (32/31)*d i
  have hi : Integrable (tilt k) (gaussian ι) :=
    tilt_int k (fun i => by dsimp [k]; linarith only [hd i])
  refine ⟨Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le,
    ((tilt_measurable d).comp hp.measurable).aestronglyMeasurable,?_,?_⟩
  · simp only [scaled_tilt]
    exact (hp.integrable_comp hi.aestronglyMeasurable).mpr hi
  simp only [scaled_tilt]
  rw [marginal hp hi,logMoment,div_mul_cancel₀ _ (by norm_num : (32:ℝ)/31 ≠ 0),
    Real.exp_nat_mul,Real.exp_log (by positivity : 0 < √62)]
  exact tilt_integral k hd

theorem tilted_product {f : Ω → ℝ} {a : ℝ} (hf : allowance μ f 32 a)
    {γ : ℝ} (hg : 0 ≤ γ) (h : γ ≤ 15/16) {σ : ι → ℝ} (hs : ∀ i, σ i ≤ 61/60)
    {Z : Ω → (ι → ℝ)} (hp : MeasurePreserving Z μ (gaussian ι)) :
    Integrable (fun x => f x * tilt (fun i => γ * σ i) (Z x)) μ ∧
    (∫ x, f x * tilt (fun i => γ * σ i) (Z x) ∂μ) ≤
      Real.exp (a + logMoment (Fintype.card ι)) := by
  refine one_tilt hf (tilt_price _ (fun i => ?_) hp)
  simpa only [mul_assoc] using moment_margin hg h (hs i)

#print axioms XuGap.LocalIndex.logMoment
#print axioms XuGap.LocalIndex.scaled_tilt
#print axioms XuGap.LocalIndex.tilt_price
#print axioms XuGap.LocalIndex.tilted_product

end XuGap.LocalIndex
end
