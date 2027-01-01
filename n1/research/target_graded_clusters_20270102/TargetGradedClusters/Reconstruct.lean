import TargetGradedClusters.Modes

/-! Fourier reconstruction in the Schwartz topology and evaluation by a continuous joint distribution. -/

namespace TargetGradedClusters
noncomputable section
open Filter Topology
open scoped SchwartzMap ContDiff
open Step16Joint
variable {d : ℕ} (a : Chart (d+1)) {δ : ℝ} (b : 0 < δ) (f : Test (d+1))
    (e : tsupport ⇑f ⊆ openCube (d+1) a)
    (l : ∀ x ∈ Function.support ⇑f, ∀ i, a i+δ ≤ x i ∧ x i ≤ a i+1-δ)

include e l in
theorem joint_series :
    HasSum (fun n => cubeCoeff (d+1) a n ⇑f • mode a b n) f := by
  change Tendsto (fun t => ∑ n ∈ t, cubeCoeff (d+1) a n ⇑f • mode a b n) atTop (𝓝 f)
  have c : HasCompactSupport ⇑f :=
    HasCompactSupport.of_support_subset_isCompact (compact_closedCube a) (by
      intro x hx i hi
      exact Set.Ioo_subset_Icc_self (e (subset_closure hx) i hi))
  apply to_schwartz (compact_closedCube a) _ _ (common_box a b f e _)
  intro k
  simp only [partial_sum]
  exact cutoffFourier_uniform_jets a δ b ⇑f k (f.smooth _) c e l k le_rfl

include e l in
theorem distribution_series (T : Test (d+1) →L[ℂ] ℂ) :
    HasSum (fun n => cubeCoeff (d+1) a n ⇑f * T (mode a b n)) (T f) := by
  simpa only [map_smul,smul_eq_mul] using (joint_series a b f e l).mapL T

end
end TargetGradedClusters

#print axioms TargetGradedClusters.joint_series
#print axioms TargetGradedClusters.distribution_series
