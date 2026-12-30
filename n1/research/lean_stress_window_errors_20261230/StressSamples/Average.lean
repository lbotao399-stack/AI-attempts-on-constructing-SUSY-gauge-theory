import StressReadings.Result

/-! Mass and error for the actual unnormalized product bumps in the selected Euclidean window. -/
noncomputable section
open MeasureTheory Filter Topology Set GoT LatticeGap
open scoped ContDiff ComplexConjugate InnerProductSpace
open StressReadings
namespace StressSamples

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {k : ℕ}
def weight (x : Points k) (m : ℕ) (y : Points k) : ℝ :=
  ∏ j, bump (x j) m (y j)

theorem nonneg (x : Points k) (m : ℕ) (y : Points k) : 0 ≤ weight x m y :=
  Finset.prod_nonneg fun j _ => (bump (x j) m).nonneg

theorem weight_int (x : Points k) (m : ℕ) : Integrable (weight x m) := by
  unfold weight
  exact Integrable.fintype_prod fun j => (bump (x j) m).integrable

def mass (x : Points k) (m : ℕ) := ∫ y, weight x m y

theorem mass_eq (x : Points k) (m : ℕ) :
    mass x m = ∏ j, ∫ y, bump (x j) m y := by
  unfold mass weight
  exact integral_fintype_prod_eq_prod (𝕜 := ℝ) (ι := Fin k) (E := fun _ => E4)
    (fun j y => bump (x j) m y)

theorem mass_pos (x : Points k) (m : ℕ) : 0 < mass x m := by
  rw [mass_eq]
  exact Finset.prod_pos fun j _ => (bump (x j) m).integral_pos

def normalized (x : Points k) (a : ℕ → ℂ) (m : ℕ) := a m / (mass x m : ℂ)

def integralRow (F : Kernel k) (x : Points k) (m : ℕ) := smear F (tests x m)

theorem normalize_error (x : Points k) (a : ℕ → ℂ) (m : ℕ) (v : ℂ) :
    dist (normalized x a m) v = ‖a m - v * (mass x m : ℂ)‖ / mass x m := by
  have p := mass_pos x m
  have hn := Complex.ofReal_ne_zero.mpr p.ne'
  have he : normalized x a m - v = (a m - v * (mass x m : ℂ)) / (mass x m : ℂ) := by
    rw [normalized, sub_div, mul_div_cancel_right₀ _ hn]
  rw [dist_eq_norm, he, norm_div, Complex.norm_real, Real.norm_of_nonneg p.le]

theorem estimate_mean {F : Kernel k} (hf : DifferentiableOn ℂ F (tube k))
    {x : Points k} (hx : x ∈ cells k) (m : ℕ) (v : ℂ) {δ : ℝ}
    (hδ : ∀ y, dist y x < width m → ‖F (euclid y) - v‖ ≤ δ) :
    dist (normalized x (integralRow F x) m) v ≤ δ := by
  rw [normalize_error, div_le_iff₀ (mass_pos x m)]
  have hi := weight_int x m
  have hj : Integrable (fun y => F (euclid y) * (weight x m y : ℂ)) := by
    simpa only [weight, product_eq] using euclidean_integrable hf (ordered hx m)
  have e : integralRow F x m - v * (mass x m : ℂ) =
      ∫ y, (F (euclid y) - v) * (weight x m y : ℂ) := by
    simp only [sub_mul]
    have hv : Integrable (fun y => v * (weight x m y : ℂ)) := hi.ofReal.const_mul v
    rw [integral_sub hj hv, integral_const_mul, integral_complex_ofReal]
    simp only [integralRow, smear, product_eq, mass, weight]
  rw [e, mass, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul δ) (Eventually.of_forall fun y => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (nonneg x m y)]
  by_cases p : weight x m y = 0
  · simp [p]
  · exact mul_le_mul_of_nonneg_right (hδ y (product_dist p)) (nonneg x m y)

theorem mean_limit {F : Kernel k} (hf : DifferentiableOn ℂ F (tube k))
    {x : Points k} (hx : x ∈ cells k) :
    Tendsto (normalized x (integralRow F x)) atTop (𝓝 (F (euclid x))) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨r, hr, h⟩ := Metric.continuousAt_iff.mp (value_cont hf hx) _ (half_pos he)
  filter_upwards [width_zero.eventually (gt_mem_nhds hr)] with m hm
  exact (estimate_mean hf hx m _ (δ := ε/2)
    (fun y hy => by rw [← dist_eq_norm]; exact (h (hy.trans hm)).le)).trans_lt (half_lt_self he)

#print axioms StressSamples.weight
#print axioms StressSamples.nonneg
#print axioms StressSamples.weight_int
#print axioms StressSamples.mass
#print axioms StressSamples.mass_eq
#print axioms StressSamples.mass_pos
#print axioms StressSamples.normalized
#print axioms StressSamples.integralRow
#print axioms StressSamples.normalize_error
#print axioms StressSamples.estimate_mean
#print axioms StressSamples.mean_limit

end StressSamples
