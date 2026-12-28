import Mathlib
namespace XuGap.NativeCompactParameterTaylor947
noncomputable section
open Set
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Exact same smooth parameter map, compact first derivative
Lipschitz. Affine Taylor remainder is quadratic in the true
parameter increment, with no uniform higher-order fit. -/
theorem compact_taylor_quadratic (f:E→F) (hf:Differentiable ℝ f)
    (x y:E) (L:ℝ) (hL:0≤L)
    (hder:∀ z∈Metric.closedBall x ‖y-x‖,
      ‖fderiv ℝ f z-fderiv ℝ f x‖≤L*‖z-x‖):
    ‖f y-f x-fderiv ℝ f x (y-x)‖≤L*‖y-x‖^2:=by
  let A:=fderiv ℝ f x
  let g:E→F:=fun z=>f z-A z
  have hg:Differentiable ℝ g:=hf.sub A.differentiable
  have hG(z:E):fderiv ℝ g z=fderiv ℝ f z-A:=by
    exact ((hf z).hasFDerivAt.sub A.hasFDerivAt).fderiv
  have hx:x∈Metric.closedBall x ‖y-x‖:=Metric.mem_closedBall_self (norm_nonneg _)
  have hy:y∈Metric.closedBall x ‖y-x‖:=by rw [Metric.mem_closedBall,dist_eq_norm]
  have hb:∀ z∈Metric.closedBall x ‖y-x‖,‖fderiv ℝ g z‖≤L*‖y-x‖:=by
    intro z hz
    rw [hG]
    exact (hder z hz).trans (mul_le_mul_of_nonneg_left (by
      rw [Metric.mem_closedBall,dist_eq_norm] at hz
      exact hz) hL)
  have h:‖g y-g x‖≤(L*‖y-x‖)*‖y-x‖:=
    (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_fderiv_le (fun z _=>hg z) hb hx hy
  have he:g y-g x=f y-f x-A (y-x):=by unfold g;rw [map_sub];abel
  rw [he] at h
  exact h.trans_eq (by ring)

variable [FiniteDimensional ℝ E]

/-- Actual C² compact derivative constants; no global boundedness
assumption for a magnetic gauge potential. -/
theorem compact_derivative_bounds (f:E→F) (hf:ContDiff ℝ 2 f) (R:ℝ):
    ∃ M L:ℝ,0≤M ∧ 0≤L ∧
      (∀ x∈Metric.closedBall (0:E) R,‖fderiv ℝ f x‖≤M) ∧
      (∀ x∈Metric.closedBall (0:E) R,∀ y∈Metric.closedBall (0:E) R,
        ‖fderiv ℝ f x-fderiv ℝ f y‖≤L*‖x-y‖):=by
  have hD:ContDiff ℝ 1 (fderiv ℝ f):=hf.fderiv_right (by norm_num)
  have hDD:Continuous (fderiv ℝ (fderiv ℝ f)):=
    (hD.fderiv_right (by norm_num:0+1≤(1:WithTop ℕ∞))).continuous
  have hc:IsCompact (Metric.closedBall (0:E) R):=isCompact_closedBall _ _
  obtain ⟨M,hM⟩:=hc.exists_bound_of_continuousOn (f := fun x : E => fderiv ℝ f x) hD.continuous.continuousOn
  obtain ⟨L,hL⟩:=hc.exists_bound_of_continuousOn (f := fun x : E => fderiv ℝ (fderiv ℝ f) x) hDD.continuousOn
  refine ⟨max M 0,max L 0,le_max_right _ _,le_max_right _ _,fun x hx=>(hM x hx).trans (le_max_left _ _),?_⟩
  intro x hx y hy
  exact (convex_closedBall (0:E) R).norm_image_sub_le_of_norm_fderiv_le
    (fun z _=>hD.differentiable (by norm_num) z)
    (fun z hz=>(hL z hz).trans (le_max_left _ _)) hy hx

end
end XuGap.NativeCompactParameterTaylor947
#print axioms XuGap.NativeCompactParameterTaylor947.compact_taylor_quadratic
#print axioms XuGap.NativeCompactParameterTaylor947.compact_derivative_bounds
