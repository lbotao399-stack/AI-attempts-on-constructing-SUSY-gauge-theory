import XuGap.NativeGridStep947
namespace XuGap.NativeGridSmoothSampling947
noncomputable section
open Set MeasureTheory
open scoped BigOperators ENNReal
open XuGap.NativeGridCells947 XuGap.NativeGridStep947

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def closedCube : Set Position := univ.pi (fun _=>Icc (0:ℝ) 1)

private theorem compactCube : IsCompact closedCube := isCompact_univ_pi (fun _=>isCompact_Icc)

private theorem convexCube : Convex ℝ closedCube := convex_pi (fun _ _=>convex_Icc _ _)

private theorem unit_subset_closed : unitCell ⊆ closedCube := by
  intro x hx
  rw [unitCell,mem_univ_pi] at hx
  rw [closedCube,mem_univ_pi]
  exact fun i=>⟨(hx i).1,(hx i).2.le⟩

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem continuous_memLp (f:Position→E) (hf:Continuous f) (p:ℝ≥0∞) :
    MemLp f p unitMeasure := by
  letI := unitMeasure_probability
  obtain ⟨M,hM⟩:=compactCube.exists_bound_of_continuousOn hf.continuousOn
  apply MemLp.of_bound hf.aestronglyMeasurable M
  filter_upwards [ae_restrict_mem (MeasurableSet.pi (Set.to_countable _) (fun _ _=>measurableSet_Ico))] with x hx
  exact hM x (unit_subset_closed hx)

omit [CompleteSpace E] in
/-- Actual smooth reference chart has a finite uniform physical Lipschitz
constant on the same closed unit cube as the native site sampling. -/
theorem smooth_lipschitz (f:Position→E) (hf:ContDiff ℝ 1 f) :
    ∃ L:ℝ, 0≤L ∧ ∀ x∈unitCell,∀ y∈unitCell,‖f x-f y‖≤L*‖x-y‖ := by
  obtain ⟨M,hM⟩:=compactCube.exists_bound_of_continuousOn (hf.continuous_fderiv (by norm_num)).continuousOn
  refine ⟨max M 0,le_max_right _ _,?_⟩
  intro x hx y hy
  exact convexCube.norm_image_sub_le_of_norm_fderiv_le
    (fun z _=> (hf.differentiable (by norm_num)).differentiableAt) (fun z hz=>(hM z hz).trans (le_max_left _ _))
    (unit_subset_closed hy) (unit_subset_closed hx)

/-- Same native, physically weighted Riemann sum is within L/n of the
continuum integral, including reference scalar inner-product functions. -/
theorem sample_sum_error (n:ℕ) (hn:0<n) (f:Position→E) (hf:Continuous f) (L:ℝ) (hL:0≤L)
    (hLip:∀ x∈unitCell,∀ y∈unitCell,‖f x-f y‖≤L*‖x-y‖) :
    ‖(∫ x,f x ∂unitMeasure)-(1/(n:ℝ))^4 • ∑ j:Site n,f (corner n j)‖≤L/(n:ℝ) := by
  letI := unitMeasure_probability
  rw [←step_integral_eq n hn,←integral_sub ((continuous_memLp f hf 1).integrable (by norm_num)) (step_integrable n _)]
  have hb : ∀ᵐ x ∂unitMeasure,‖f x-step n (fun j=>f (corner n j)) x‖≤L/(n:ℝ) := by
    filter_upwards [ae_restrict_mem (MeasurableSet.pi (Set.to_countable _) (fun _ _=>measurableSet_Ico))] with x hx
    obtain ⟨j,hj⟩:=gridCell_cover n hn x hx
    rw [step_on_cell n hn _ j x hj]
    have h := (hLip x hx (corner n j) (gridCell_subset n hn j (corner_mem_cell n hn j))).trans
      (mul_le_mul_of_nonneg_left (gridCell_corner_distance n hn j x hj) hL)
    simpa [div_eq_mul_inv] using h
  simpa using norm_integral_le_of_norm_le_const hb

theorem smooth_sample_sum_error (f:Position→E) (hf:ContDiff ℝ 1 f) :
    ∃ L:ℝ,0≤L ∧ ∀ n:ℕ,0<n→
      ‖(∫ x,f x ∂unitMeasure)-(1/(n:ℝ))^4 • ∑ j:Site n,f (corner n j)‖≤L/(n:ℝ) := by
  obtain ⟨L,hL,h⟩:=smooth_lipschitz f hf
  exact ⟨L,hL,fun n hn=>sample_sum_error n hn f hf.continuous L hL h⟩
end
end XuGap.NativeGridSmoothSampling947
#print axioms XuGap.NativeGridSmoothSampling947.continuous_memLp
#print axioms XuGap.NativeGridSmoothSampling947.smooth_lipschitz
#print axioms XuGap.NativeGridSmoothSampling947.sample_sum_error
#print axioms XuGap.NativeGridSmoothSampling947.smooth_sample_sum_error
