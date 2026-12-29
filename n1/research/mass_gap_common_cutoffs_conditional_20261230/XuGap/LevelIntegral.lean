import XuGap.LevelMean
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Moving-block convergence under a common integral

In the radial application f is the divided norm extended by zero
past the moving endpoint. Its majorant is a constant times exp (−t).
The sector in a block is chosen before integration. In particular
there is no measurability assumption on a supremum over sectors.
-/
noncomputable section
open Real Filter Topology MeasureTheory
namespace XuGap

variable {Λ X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem levelMean_integral (f : ℕ → X → ℝ) (hf : ∀ j, Integrable (f j) μ) (n : ℕ) :
    (∫ t, levelMean (fun j => f j t) n ∂μ) = levelMean (fun j => ∫ t, f j t ∂μ) n := by
  simp only [levelMean,integral_div]
  rw [integral_finset_sum _ fun k _ => hf (n+k)]

theorem meanSmall_integral (f : Λ → ℕ → X → ℝ) (g : X → ℝ)
    (h0 : ∀ l j t, 0 ≤ f l j t) (hi : ∀ l j, Integrable (f l j) μ)
    (hg : Integrable g μ) (hb : ∀ᵐ t ∂μ, ∀ l j, f l j t ≤ g t)
    (hs : ∀ᵐ t ∂μ, MeanSmall (fun l j => f l j t)) :
    MeanSmall (fun l j => ∫ t, f l j t ∂μ) := by
  refine ⟨fun l j => integral_nonneg (h0 l j),?_⟩
  intro l
  let F (n : ℕ) (t : X) := levelMean (fun j => f (l n) j t) n
  have hm (n : ℕ) : AEStronglyMeasurable (F n) μ := by
    have h := integrable_finset_sum (Finset.range (n+1)) (f := fun k => f (l n) (n+k))
      (fun k _ => hi (l n) (n+k))
    exact (h.div_const ((n:ℝ)+1)).aestronglyMeasurable
  have hF (n : ℕ) : ∀ᵐ t ∂μ, ‖F n t‖ ≤ g t := by
    filter_upwards [hb] with t ht
    have p : 0 ≤ F n t := levelMean_nonneg n (fun k => h0 _ k t)
    rw [Real.norm_of_nonneg p]
    exact (levelMean_le (f := fun j => f (l n) j t) (g := fun _ => g t)
      (n := n) (fun j _ _ => ht _ j)).trans_eq (levelMean_const (g t) n)
  have hlim := tendsto_integral_of_dominated_convergence (μ := μ) (F := F)
    (f := fun _ => (0:ℝ)) g hm hg hF (hs.mono fun _ ht => ht.2 l)
  rw [integral_zero] at hlim
  exact hlim.congr' (Eventually.of_forall fun n => levelMean_integral _ (hi (l n)) n)

theorem meanSmall_series (f : Λ → ℕ → ℕ → ℝ) (g : ℕ → ℝ)
    (h0 : ∀ l j k, 0 ≤ f l j k) (hg0 : ∀ k, 0 ≤ g k) (hg : Summable g)
    (hb : ∀ l j k, f l j k ≤ g k)
    (hs : ∀ k, MeanSmall (fun l j => f l j k)) :
    MeanSmall (fun l j => ∑' k, f l j k) := by
  have hi (l j) : Integrable (f l j) Measure.count := by
    rw [integrable_count_iff]
    simp only [Real.norm_of_nonneg (h0 l j _)]
    exact Summable.of_nonneg_of_le (h0 l j) (hb l j) hg
  have hi' : Integrable g Measure.count := by
    rw [integrable_count_iff]
    simp only [Real.norm_of_nonneg (hg0 _)]
    exact hg
  have h := meanSmall_integral f g h0 hi hi'
    (Eventually.of_forall fun k l j => hb l j k) (Eventually.of_forall hs)
  have e (l j) : (∫ t, f l j t ∂Measure.count) = ∑' k, f l j k := by
    rw [integral_countable' (hi l j)]
    simp
  simpa only [e] using h

#print axioms XuGap.levelMean_integral
#print axioms XuGap.meanSmall_integral
#print axioms XuGap.meanSmall_series
end XuGap
