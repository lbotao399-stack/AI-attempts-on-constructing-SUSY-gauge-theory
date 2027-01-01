import ChargeLimit.SealSmooth

/-! A fixed open plateau for the whole product. Neither the number of factors nor the period enters its radius. -/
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

def Plateau (a : ℝ) (c : SU2 → ℝ) : Prop :=
  ∀ {N : ℕ+} {X : Chart.Field N}, ‖X‖ < a → cutoff c X = 1

lemma loop_cont : Continuous Chart.loop := by
  have hc := Chart.Coordinates.link_continuous
  have hp (i : Fin 4) : Continuous (fun z : Chart.Box => Chart.link (z i)) :=
    hc.comp (continuous_apply i)
  exact ((hp 0).mul (hp 1)).mul ((hp 2).mul (hp 3)).inv

theorem Profile.interior (h : Profile η c) : ∃ a : ℝ, 0 < a ∧ Plateau a c := by
  have ht : Tendsto Chart.loop (𝓝 0) (𝓝 1) := by
    simpa only [Chart.loop_zero] using loop_cont.tendsto 0
  obtain ⟨a,ha,hs⟩ := Metric.mem_nhds_iff.mp (ht.eventually h.flat)
  refine ⟨a,ha,?_⟩
  intro N X hx
  unfold cutoff
  refine Finset.prod_eq_one fun p _ => ?_
  rw [← Chart.loop_eq]
  exact hs (show read p X ∈ ball 0 a from mem_ball.mpr (by
    rw [dist_zero_right]
    exact (Chart.read_le p X).trans_lt hx))

lemma Plateau.agreement (h : Plateau a c) (hx : ‖X‖ < a) (β : ℝ) :
    marked β c =ᶠ[𝓝 X] boltz (energy β) := by
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with Y hy
  rw [marked,Pi.mul_apply,h (X:=Y) hy,mul_one]

lemma Plateau.positive (h : Plateau a c) (hc : IsCutoff c) (hx : Chart.Fiber A X)
    (hu : ‖X‖ < a) (β : ℝ) : 0 < TreeHaar.density β c (Tree.lift A 1) := by
  apply (TreeHaar.exists_positive β hc _).mpr
  refine ⟨_,hx.product,?_⟩
  rw [Laplace.weight_eq β hc]
  have he := h hu
  unfold cutoff at he
  rw [he,mul_one]
  exact Real.exp_pos _

end ChargeLimit.BoxLaw
