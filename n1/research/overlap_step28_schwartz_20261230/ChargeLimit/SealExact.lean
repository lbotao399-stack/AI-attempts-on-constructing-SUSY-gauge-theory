import ChargeLimit.SealField

/-! Equality with a single positive normalization for every allowed translation and every real coupling. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator
namespace ChargeLimit.BoxLaw

open Chart (Index Bounds hessian action here read slot line)
open FreeHessian (I idx)
open LocalResponse (steps Damped Core Coarse cross lift)
open Force (Face faces visits)
open Brascamp.Mesh (Lower Potential Regular Smooth mean covariance cost Centered)
variable {N : ℕ+} {c : SU2 → ℝ} {β r a b t s κ p q K M : ℝ}
variable {i j : I N} {x y z : Index N} {X Y Z : Chart.Field N} {f : Face N}
variable {u v w : Flat N} {W : Chart.Field N} {δ : ℝ}
open Force (chord)
open Haar (Links law Edge)
open TreeHaar (fill Free)
variable {U : GaugeField (N*2)} {V : GaugeField N} {A : Tree.Links N}
  {G : Links (Free N)} {η : ℝ}

theorem Fit.integrate (J : Fit η r) (h : Profile η c) (N : ℕ+) :
    ∃ D : ℝ, 0 < D ∧ ∀ (β : ℝ) (A : Tree.Links N) (X : Chart.Field N), Chart.Fiber A X →
      ‖project N X‖ ≤ r/2 → SmallLinks η (Tree.lift A 1) →
      Laplace.partition β c (Tree.lift A 1) = D * confined r β c X := by
  obtain ⟨D,hD,he⟩ := J.law h N
  refine ⟨D,hD,?_⟩
  intro β A X hx hu hv
  rw [he β _ hv _ hu,confined,slice,setIntegral_congr_set (closed_ae J.pos)]
  congr 1
  apply setIntegral_congr_fun measurableSet_closedBall
  intro v hv'
  rw [mem_closedBall,dist_zero_right] at hv'
  have hp : project N (X + embed N v) = v + project N X := by
    rw [map_add,project_embed,add_comm]
  dsimp only
  rw [← hp]
  exact packed_field h (fiber_add hx v) (by
    rw [hp]
    exact (norm_add_le _ _).trans (by linarith only [hv',hu,J.pos,J.twice,J.W.small])) β

lemma fiber_scale (hx : Chart.Fiber A X) (t : ℝ) : Chart.Fiber (t • A) (t • X) := by
  unfold Chart.Fiber
  rw [map_smul,← smul_sub]
  intro i hi
  rw [Pi.smul_apply,hx i hi,smul_zero]

end ChargeLimit.BoxLaw
