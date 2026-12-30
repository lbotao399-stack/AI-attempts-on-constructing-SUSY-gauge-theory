import StressReadings.Window

/-! The radii hitting a given center may form any cofinal subset. -/
noncomputable section
open MeasureTheory Filter Topology Set GoT LatticeGap
open scoped ContDiff ComplexConjugate InnerProductSpace
namespace StressReadings

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {k : ℕ}
theorem at_center {F : Kernel k} (hf : DifferentiableOn ℂ F (tube k))
    {x : Points k} (hx : x ∈ cells k) (hz : ∃ᶠ m in atTop, smear F (tests x m) = 0) :
    F (euclid x) = 0 := by
  by_contra h0
  obtain ⟨r, hr, step⟩ := Metric.continuousAt_iff.mp (value_cont hf hx) _
    (half_pos (norm_pos_iff.mpr h0))
  obtain ⟨m, hm, w⟩ := (hz.and_eventually (width_zero.eventually (gt_mem_nhds hr))).exists
  have e : (∫ y : Points k, F (euclid y) * ((∏ j, bump (x j) m (y j) : ℝ) : ℂ)) = 0 := by
    simpa only [smear, product_eq] using hm
  refine h0 (peak volume (f := fun y : Points k => F (euclid y))
    (φ := fun y => ∏ j, bump (x j) m (y j))
    (fun y => Finset.prod_nonneg fun j _ => (bump (x j) m).nonneg)
    (Integrable.fintype_prod fun j => (bump (x j) m).integrable) ?_ ?_ ?_ e)
  · simpa only [product_eq] using euclidean_integrable hf (ordered hx m)
  · rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (ι := Fin k) (E := fun _ => E4)
      (fun j y => bump (x j) m y)]
    exact Finset.prod_pos fun j _ => (bump (x j) m).integral_pos
  · intro y hy
    rw [← dist_eq_norm]
    exact (step ((product_dist hy).trans w)).le

theorem at_cells {F : Kernel k} (hf : DifferentiableOn ℂ F (tube k))
    (hz : ∀ x ∈ centers k, ∃ᶠ m in atTop, smear F (tests x m) = 0)
    {x : Points k} (hx : x ∈ cells k) : F (euclid x) = 0 := by
  obtain ⟨y,hy,ty⟩ := mem_closure_iff_seq_limit.mp ((centers_spec k).2.2 hx)
  have e : Tendsto (fun n => F (euclid (y n))) atTop (𝓝 (F (euclid x))) :=
    (value_cont hf hx).tendsto.comp ty
  refine tendsto_nhds_unique e (tendsto_const_nhds.congr ?_)
  exact fun n => (at_center hf ((centers_spec k).1 (hy n)) (hz _ (hy n))).symm

#print axioms StressReadings.at_center
#print axioms StressReadings.at_cells

end StressReadings
