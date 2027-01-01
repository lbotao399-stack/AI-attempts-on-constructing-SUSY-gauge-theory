import ChargeLimit.SealLaw

/-! Identify the translated integrand pointwise in the full chart, with its exact middle-angle density. -/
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

def cutoff (c : SU2 → ℝ) (X : Chart.Field N) :=
  ∏ p ∈ faces N, c (Force.loop p (Chart.field X))

def marked (β : ℝ) (c : SU2 → ℝ) : Chart.Field N → ℝ :=
  boltz (energy β) * cutoff c

def confined (r β : ℝ) (c : SU2 → ℝ) (X : Chart.Field N) := slice r (marked β c) X

lemma fiber_add (hx : Chart.Fiber A X) (u : Flat N) : Chart.Fiber A (X+embed N u) := by
  intro j hj
  rw [Pi.sub_apply,Pi.add_apply,free _ j hj,add_zero]
  exact hx j hj

lemma fiber_read (hx : Chart.Fiber A X) :
    Chart.field X = fill (Tree.lift A 1) (LocalHaar.put (pack N (project N X))) := by
  apply TreeHaar.determine hx.fixed (TreeHaar.fixed _ _)
  · rw [hx.product,TreeHaar.product]
  intro e
  rw [TreeHaar.free]
  rfl

lemma project_factor (hx : ‖project N X‖ ≤ 1) :
    Real.exp (-barrier X) = LocalHaar.cosines (pack N (project N X)) := by
  rw [← barrier_factor hx]
  simp only [barrier,mid,embedded]
  rfl

lemma packed_field (h : Profile η c) (hx : Chart.Fiber A X) (hy : ‖project N X‖ ≤ 1)
    (β : ℝ) :
    packed β c (Tree.lift A 1) (project N X) = marked β c X := by
  rw [packed,Laplace.integrand,Laplace.action,Laplace.prefactor,← fiber_read hx,
    Laplace.weight_eq 0 h.valid,zero_mul,Real.exp_zero,one_mul,← project_factor hy,
    marked,Pi.mul_apply,boltz,energy,neg_add,Real.exp_add,neg_mul,cutoff]
  ring

end ChargeLimit.BoxLaw
