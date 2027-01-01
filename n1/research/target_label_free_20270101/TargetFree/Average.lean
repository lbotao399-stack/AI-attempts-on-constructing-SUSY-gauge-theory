import TargetFree.Product

/-! Integrate a continuous, separated kernel against a pair of unit profiles. -/

namespace TargetFree
open Matrix
noncomputable section
open Paper TargetReconstruction MeasureTheory Filter
open scoped ContDiff Topology SchwartzMap

def average (f g : Test) (F : Pair → ℂ) : ℂ :=
  ∫ z, weight f g z * F z ∂volume.prod volume

variable {r : ℝ} {x y : Space} {f g : Test}

theorem average_bound (hf : ProfileAt r x f) (hg : ProfileAt r y g) (h : Separated f g)
    {F : Pair → ℂ} (hF : ∀ z : Pair, z.2 3 < z.1 3 → ContinuousAt F z)
    {ε : ℝ} (locality : ∀ z : Pair, dist z (x,y) ≤ r → ‖F z - F (x,y)‖ ≤ ε) :
    ‖average f g F - F (x,y)‖ ≤ ε := by
  let μ : Measure Pair := volume.prod volume
  have hw : Integrable (weight f g) μ :=
    (weight_continuous f g).integrable_of_hasCompactSupport (weight_compact h)
  have val : average f g F - F (x,y) =
      ∫ z, weight f g z * F z - weight f g z * F (x,y) ∂μ := by
    rw [integral_sub (integrable_weighted h F hF) (hw.mul_const _),integral_mul_const,
      mass_one hf hg,one_mul]
    rfl
  rw [val]
  calc
    _ ≤ ∫ z, ‖weight f g z‖ * ε ∂μ := by
      refine norm_integral_le_of_norm_le (hw.norm.mul_const ε) (Filter.Eventually.of_forall ?_)
      intro z
      rw [← mul_sub,norm_mul]
      by_cases e : weight f g z = 0
      · simp [e]
      · obtain ⟨a,b⟩ := weight_support e
        exact mul_le_mul_of_nonneg_left (locality z (product_radius hf hg a b)) (norm_nonneg _)
    _ = _ := by rw [integral_mul_const,abs_mass_one hf hg,one_mul]

theorem average_limit {r : ℕ → ℝ} {f g : ℕ → Test} (hxy : y 3 < x 3)
    (hr : Tendsto r atTop (𝓝 0)) (hf : ∀ n, ProfileAt (r n) x (f n))
    (hg : ∀ n, ProfileAt (r n) y (g n))
    {F : Pair → ℂ} (hF : ∀ z : Pair, z.2 3 < z.1 3 → ContinuousAt F z) :
    Tendsto (fun n => average (f n) (g n) F) atTop (𝓝 (F (x,y))) := by
  obtain ⟨d,hd,hsep⟩ := profile_room hxy
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have h₀ : ∀ᶠ z in 𝓝 (x,y), dist (F z) (F (x,y)) < ε/2 :=
    Metric.tendsto_nhds.mp (hF (x,y) hxy) _ (half_pos he)
  obtain ⟨δ,hδ,b⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp h₀
  filter_upwards [hr.eventually (ge_mem_nhds hd),hr.eventually (ge_mem_nhds hδ)] with n nd nδ
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (average_bound (hf n) (hg n) (hsep _ nd _ _ (hf n) (hg n)) hF ?_)
    (half_lt_self he)
  intro z hz
  rw [← dist_eq_norm]
  exact (@b z (hz.trans nδ)).le

end
end TargetFree

#print axioms TargetFree.average
#print axioms TargetFree.average_bound
#print axioms TargetFree.average_limit
