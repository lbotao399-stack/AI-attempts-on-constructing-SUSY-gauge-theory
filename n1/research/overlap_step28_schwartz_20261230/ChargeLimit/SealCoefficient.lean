import ChargeLimit.SealLog
import ChargeLimit.SealSmooth
import ChargeLimit.SealQuadratic

/-! Exact finite-coupling second derivative of the true integrated Wilson density on every velocity and every rooted extension. -/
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

lemma Fit.le_one (J : Fit η r) : r ≤ 1 := by linarith only [J.twice,J.pos,J.W.small]

lemma Fit.smooth (J : Fit η r) (h : Profile η c) (N : ℕ+) (β : ℝ) :
    ContDiffAt ℝ 2 (freeEnergy (confined r β c)) (0:Chart.Field N) :=
  ((confined_smooth h.valid J.pos J.le_one β N).log (J.positive h N β).ne').neg

theorem Fit.coefficient (J : Fit η r) (h : Profile η c) (hb : 0 < β)
    (hx : Chart.Fiber A X) :
    fderiv ℝ (freeEnergy (confined r β c)) 0 X = 0 ∧
    hessian (freeEnergy (confined r β c)) 0 X X / 2 =
      β/4 * Thermal.Model.coefficient β c (Tree.lift A) := by
  apply from_quotient (J.smooth h N β)
  apply (((Thermal.Model.fixed_temperature h.valid
    (Thermal.Model.lifted A) (Tree.lifted A) hb).const_mul (β/4))).congr'
  filter_upwards [(J.log h hx).filter_mono nhdsWithin_le_nhds] with t ht
  rw [(ht β).2]
  field_simp

lemma optimum_cost (L : Bounds c) (A : Tree.Links N) :
    hessian wilson 0 (Chart.encode (Forest.optimum N A)) (Chart.encode (Forest.optimum N A)) =
      Tree.effective A / 8 := by
  have he := Chart.Bounds.flat L.valid (Chart.encode (Forest.optimum N A))
  rw [Chart.links_encode,Forest.optimum_energy,Chart.diag,
    wilson_hess L (by simpa using (radius_pos L).le)] at he
  linarith only [he]

end ChargeLimit.BoxLaw
