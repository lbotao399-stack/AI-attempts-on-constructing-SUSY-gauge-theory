import ChargeLimit.SealExact
import ChargeLimit.JointEstimate

/-! A common chart near the trivial coarse connection, with a germ uniform in the coupling. -/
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

lemma Fit.coarse (J : Fit η r) (A : Tree.Links N) :
    ∀ᶠ t in 𝓝 0, SmallLinks η (Tree.lift A t) := by
  apply eventually_all.mpr
  intro e
  have ht := (Gibbs.continuous_chord.tendsto _).comp
    (((continuous_apply e).tendsto _).comp (Laplace.tendsto_cold (Tree.lifted A)))
  have he : chord ((1:GaugeField N) e) < η := by
    change chord 1 < _
    rw [Forest.su.unit]
    exact J.scale
  exact (ht.eventually (gt_mem_nhds he)).mono fun _ h => le_of_lt h

theorem Fit.ray (J : Fit η r) (h : Profile η c) (hx : Chart.Fiber A X) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ t in 𝓝 (0:ℝ), ∀ β,
      Laplace.partition β c (Tree.lift A t) = D * confined r β c (t • X) := by
  obtain ⟨D,hD,hq⟩ := J.integrate h N
  refine ⟨D,hD,?_⟩
  have ht : Tendsto (fun t : ℝ => ‖project N (t • X)‖) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul,map_zero,norm_zero] using
      (show Continuous (fun t : ℝ => ‖project N (t • X)‖) by fun_prop).tendsto 0
  filter_upwards [J.coarse A,ht.eventually (gt_mem_nhds (half_pos J.pos))] with t hh hu
  intro β
  rw [← Gibbs.ray] at hh ⊢
  exact hq β _ _ (fiber_scale hx t) (le_of_lt hu) hh

end ChargeLimit.BoxLaw
