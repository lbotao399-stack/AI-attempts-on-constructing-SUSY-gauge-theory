import XuGap.PositiveBudget
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Vanishing on an eventually absent flag of a fixed measure
-/

open MeasureTheory Filter Topology

variable {T : Type} [MeasurableSpace T] {μ : Measure T} {F : T → ℝ}

theorem dominated_budget {B : T → ℝ} (m : Measurable F) (p : ∀ x, 0 ≤ F x)
    (hb : Integrable B μ) (h : ∀ x, F x ≤ B x) :
    Integrable F μ ∧ (∫ x, F x ∂μ) ≤ ∫ x, B x ∂μ :=
  ((Budget.of_integral hb le_rfl).weaken h).integrate m p

theorem vanishing_restriction {E : ℝ → Set T} (hm : ∀ d, MeasurableSet (E d))
    (h : ∀ x, ∀ᶠ d : ℝ in 𝓝 0, x ∉ E d) (hf : Integrable F μ) :
    Tendsto (fun d => ∫ x, (E d).indicator F x ∂μ) (𝓝 0) (𝓝 0) := by
  have t : Tendsto (fun d => ∫ x, (E d).indicator F x ∂μ) (𝓝 0)
      (𝓝 (∫ _ : T, (0 : ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖F x‖)
    · exact Eventually.of_forall fun d => (hf.indicator (hm d)).aestronglyMeasurable
    · refine Eventually.of_forall fun d => ae_of_all _ fun x => ?_
      by_cases hx : x ∈ E d
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_not_mem hx,norm_zero]
        exact norm_nonneg _
    · exact hf.norm
    · refine ae_of_all _ fun x => tendsto_const_nhds.congr' ?_
      filter_upwards [h x] with d hd
      exact (Set.indicator_of_not_mem hd F).symm
  simpa only [integral_zero] using t

theorem vanishing_under_flag {E : ℝ → Set T} (hm : ∀ d, MeasurableSet (E d))
    (h : ∀ x, ∀ᶠ d : ℝ in 𝓝 0, x ∉ E d) (hf : Integrable F μ)
    {G : ℝ → T → ℝ} (p : ∀ d x, 0 ≤ G d x)
    (m : ∀ d, Measurable (G d)) (e : ∀ d x, G d x ≤ (E d).indicator F x) :
    Tendsto (fun d => ∫ x, G d x ∂μ) (𝓝 0) (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (vanishing_restriction hm h hf)
  · exact fun d => integral_nonneg (p d)
  · exact fun d => (dominated_budget (m d) (p d) (hf.indicator (hm d)) (e d)).2

#print axioms XuGap.OriginalMeasure.Occupied.dominated_budget
#print axioms XuGap.OriginalMeasure.Occupied.vanishing_restriction
#print axioms XuGap.OriginalMeasure.Occupied.vanishing_under_flag

end XuGap.OriginalMeasure.Occupied
