import ChargeLimit.ResponseSmooth

/-! Quadratic stability under a change of direction about a stationary point. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.SecondVariation

open scoped ContDiff
open Chart (line hessian diag first second)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {f : X → ℝ} {u v : X} {t r M a : ℝ}

theorem drift (h : ContDiffAt ℝ 2 f 0) (h0 : fderiv ℝ f 0 = 0) :
    ∃ K r : ℝ, 0 < K ∧ 0 < r ∧ ∀ x y : X, ∀ R : ℝ,
      ‖x‖ ≤ R → ‖y‖ ≤ R → R ≤ r → |f x - f y| ≤ K * R * ‖x-y‖ := by
  obtain ⟨K,S,hS,he⟩ := (Chart.one h).exists_lipschitzOnWith
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp
    ((show ∀ᶠ x in 𝓝 (0:X), x ∈ S from hS).and (h.eventually (by norm_num)))
  refine ⟨max 1 K,r,one_pos.trans_le (le_max_left _ _),hr,?_⟩
  intro x y R hx hy hR
  have hu := closedBall_subset_closedBall hR (x:=(0:X))
  rw [← Real.norm_eq_abs]
  apply (convex_closedBall (0:X) R).norm_image_sub_le_of_norm_fderiv_le
    (f:=f) (fun z hz => (hb (hu hz)).2.differentiableAt (by norm_num)) _
    (by rwa [mem_closedBall,dist_zero_right]) (by rwa [mem_closedBall,dist_zero_right])
  intro z hz
  have hd := he.dist_le_mul z (hb (hu hz)).1 0 (mem_of_mem_nhds hS)
  rw [h0,dist_zero_right,dist_zero_right] at hd
  rw [mem_closedBall,dist_zero_right] at hz
  exact hd.trans (mul_le_mul (le_max_right _ _) hz (norm_nonneg _) (by positivity))

end ChargeLimit.SecondVariation
