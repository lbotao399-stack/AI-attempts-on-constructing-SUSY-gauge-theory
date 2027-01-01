import ChargeLimit.BoxSpace

/-! Exact first and second derivatives along affine maps into a finite-dimensional action. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.BoxLaw

open Chart (Index Bounds hessian action here read slot line)
open FreeHessian (I idx)
open LocalResponse (steps Damped Core Coarse cross lift)
open Force (Face faces visits)
open Brascamp.Mesh (Lower Potential Regular Smooth mean covariance cost Centered)
variable {N : ℕ+} {c : SU2 → ℝ} {β r a b t s κ p q K M : ℝ}
variable {i j : I N} {x y z : Index N} {X Y Z : Chart.Field N} {f : Face N}
variable {u v w : Flat N} {W : Chart.Field N} {δ : ℝ}

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {g : F → ℝ} {e : E} {A : E →L[ℝ] F} {b : F}

lemma first_affine (hg : ContDiffAt ℝ 2 g (b + A e)) (v : E) :
    fderiv ℝ (fun z => g (b + A z)) e v = fderiv ℝ g (b + A e) (A v) := by
  have h := (hg.differentiableAt (by norm_num)).hasFDerivAt.comp e
    (A.hasFDerivAt.const_add b)
  exact DFunLike.congr_fun h.fderiv v

lemma second_affine (hg : ContDiffAt ℝ 2 g (b + A e)) (u v : E) :
    hessian (fun z => g (b + A z)) e u v = hessian g (b + A e) (A u) (A v) := by
  have h1 : ContDiffAt ℝ 2 (fun z => g (b + A z)) e :=
    hg.comp e (contDiffAt_const.add A.contDiff.contDiffAt)
  have h2 := Chart.second (f:=fun z => g (b + A z)) (u:=u) (x:=e) (t:=0)
    (by rwa [Chart.start]) v
  have h3 := Chart.second (f:=g) (u:=A u) (x:=b+A e) (t:=0)
    (by rwa [Chart.start]) (A v)
  rw [Chart.start] at h2 h3
  apply h2.unique
  apply h3.congr_of_eventuallyEq
  have hb := (A.continuous.comp (Chart.smooth_line e u).continuous).const_add b
  have hh : Tendsto (fun t => b + A (line e u t)) (𝓝 0) (𝓝 (b + A e)) :=
    by simpa using hb.tendsto 0
  filter_upwards [hh.eventually (hg.eventually (by norm_num))] with t ht
  rw [first_affine ht,line,line,map_add,map_smul,add_assoc]

end

end ChargeLimit.BoxLaw
