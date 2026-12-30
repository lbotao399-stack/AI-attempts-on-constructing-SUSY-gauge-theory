import SoftRank.Found
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! One continuous search captures a fixed fraction of the mass of the event. -/
noncomputable section
namespace SoftRank
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Matrix Finset
open XuGap.WardGram
variable {I X : Type} [Fintype I] [TopologicalSpace X]
   {M : Matrix I I ℂ} {u b : ℝ} {x y : I → ℂ}
open MeasureTheory
variable [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} {A : X → Matrix I I ℂ} {w : X → ℝ} {V : Set X}

theorem capture (hc : Continuous A) (hu : 0 < u) (hw : Continuous w) (h0 : 0 ≤ w)
    (hi : Integrable w μ) (hV : MeasurableSet V) (hm : 0 < ∫ x in V, w x ∂μ)
    (hs : ∀ x ∈ V, w x ≠ 0 → possible (A x) u) :
    ∃ z : X → I → ℂ, Continuous z ∧ (∀ x, permitted (A x) u (z x)) ∧
      (∫ x in V, w x ∂μ)/8 ≤ ∫ x, w x * len (z x)^2 ∂μ := by
  let v := fun j x => search (A x) u (roster I) j
  let f := fun j x => w x * len (v j x)^2
  have hv (j) : Continuous (v j) := (search_continuous u (roster I) j).comp hc
  have hf (j) : AEStronglyMeasurable (f j) μ :=
    (hw.mul ((continuous_length.comp (hv j)).pow 2)).aestronglyMeasurable
  have hd (x : X) (y : I → ℂ) (h : len y ≤ 1) : ‖w x * len y^2‖ ≤ w x := by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (h0 x) (sq_nonneg _))]
    exact mul_le_of_le_one_right (h0 x) (by nlinarith [len_nonneg y])
  have hb (j x) : ‖f j x‖ ≤ w x :=
    hd x _ (search_bound hu.le (A x) (roster I) j).1
  choose z hz he using fun x => stable (A x) u
  let g := fun x => w x * len (z x)^2
  have heq (x) : ∀ᶠ j in atTop, f j x = g x := by
    filter_upwards [he x] with j hj
    simp only [f,g,v,hj]
  have ht : ∀ᵐ x ∂μ, Tendsto (fun j => f j x) atTop (𝓝 (g x)) :=
    Eventually.of_forall fun x => tendsto_nhds_of_eventually_eq (heq x)
  have hg : Integrable g μ := hi.mono' (aestronglyMeasurable_of_tendsto_ae atTop hf ht)
    (Eventually.of_forall fun x => by
      obtain ⟨j,hj⟩ := (heq x).exists
      rw [← hj]
      exact hb j x)
  have hlim := tendsto_integral_of_dominated_convergence w hf hi
    (fun j => Eventually.of_forall (hb j)) ht
  have hlo : (∫ x in V, w x ∂μ)/4 ≤ ∫ x, g x ∂μ := by
    rw [← integral_indicator hV,← integral_div]
    apply integral_mono ((hi.indicator hV).div_const _) hg
    intro x
    dsimp [g]
    by_cases h : x ∈ V
    · rw [Set.indicator_of_mem h]
      by_cases hw0 : w x = 0
      · simp [hw0]
      have hl := hz x (hs x h hw0)
      nlinarith [mul_le_mul_of_nonneg_left (show 1/4 ≤ len (z x)^2 by nlinarith) (h0 x)]
    · rw [Set.indicator_of_not_mem h,zero_div]
      exact mul_nonneg (h0 x) (sq_nonneg _)
  obtain ⟨j,hj⟩ := (hlim.eventually (lt_mem_nhds
    (show (∫ x in V, w x ∂μ)/8 < ∫ x, g x ∂μ by linarith))).exists
  exact ⟨v j,hv j,fun x => search_bound hu.le _ _ _,hj.le⟩

#print axioms SoftRank.capture

end SoftRank
end
