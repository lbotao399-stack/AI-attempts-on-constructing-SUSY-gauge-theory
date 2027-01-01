import ChargeLimit.LayerWeight

/-! The relative partition function and the integrated second variation as an actual bilinear form. -/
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
variable {L : Bounds c} {F G : Flat N → ℝ} {C : ℝ}
open Chart (Box)
open FreeHessian (readL)
open Laplace.Probe (diff)
open FreeHessian (stars)
open Brascamp.Mesh (partialAt)
variable {d e : Coarse N}
variable {c' : SU2 → ℝ} {T : Setup c'} {η : ℝ}
open Brascamp.Mesh (domain density total moment)
open Laplace.Probe (turns Spins)
variable {P Q : Chart.Field N → ℝ}
open Laplace.Probe (Jet)
variable {B D : ℝ}
open Brascamp.Mesh (measurable_domain mean_mono mean_scale mean_const)
open Laplace.Probe (residual residual_smooth residual_vanishes)
variable {m : ℕ}

def surface (r β : ℝ) (c : SU2 → ℝ) (X : Chart.Field N) :=
  (∫ u in domain (I N) r, layer β c u X) / total r (potential (N:=N) β)

abbrev Bilinear (N : ℕ+) := Chart.Field N →L[ℝ] Chart.Field N →L[ℝ] ℝ

def curvature (r β : ℝ) (c : SU2 → ℝ) (N : ℕ+) : Bilinear N :=
  (total r (potential (N:=N) β))⁻¹ •
    ∫ u in domain (I N) r, hessian (layer β c u) 0

lemma on_cube {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Flat N → E} (hr : 0 < r) (hg : Continuous g) :
    IntegrableOn g (domain (I N) r) :=
  (ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
    hg.continuousOn).mono_set (Brascamp.Mesh.radius hr)

lemma layer_int (hc : IsCutoff c) (hr : 0 < r) (β : ℝ) (X : Chart.Field N) :
    IntegrableOn (fun u => layer β c u X) (domain _ r) := on_cube hr (layer_cont hc β X)

lemma curvature_int (hc : IsCutoff c) (hr : 0 < r) (β : ℝ) (Y Z : Chart.Field N) :
    IntegrableOn (fun u => hessian (layer β c u) 0 Y Z) (domain _ r) :=
  on_cube hr (((layer_hessian hc β N).clm_apply continuous_const).clm_apply continuous_const)

lemma curvature_eq (hc : IsCutoff c) (hr : 0 < r) (β : ℝ) (Y Z : Chart.Field N) :
    curvature r β c N Y Z =
      (∫ u in domain (I N) r, hessian (layer β c u) 0 Y Z) /
        total r (potential (N:=N) β) := by
  have hi := on_cube (N:=N) (E:=Bilinear N) (g:=fun u => hessian (layer β c u) 0) hr
    (by exact layer_hessian hc β N)
  rw [curvature,smul_apply,smul_apply,smul_eq_mul,ContinuousLinearMap.integral_apply hi,
    ContinuousLinearMap.integral_apply (hi.apply_continuousLinearMap Y),div_eq_inv_mul]

lemma surface_eq (hr : 0 < r) (hs : r ≤ 1) (β : ℝ) (c : SU2 → ℝ) (N : ℕ+) :
    surface r β c (0:Chart.Field N) = avg r β (retain (N:=N) c) := by
  unfold surface avg mean moment
  congr 1
  refine setIntegral_congr_fun (measurable_domain _ _) fun u hu => layer_zero _ _ ?_
  have hh := Brascamp.Mesh.radius hr hu
  rw [mem_closedBall,dist_zero_right] at hh
  exact hh.trans hs

lemma surface_even (hc : IsCutoff c) (hr : 0 < r) (β : ℝ) (h : Reversed X) :
    surface r β c (-X) = surface r β c X := by
  rw [surface,surface,← reflected_integral hr 0 (fun u => layer β c u (-X))]
  unfold Reversed at h
  simp only [← h,layer_reflect hc]

end ChargeLimit.BoxLaw
