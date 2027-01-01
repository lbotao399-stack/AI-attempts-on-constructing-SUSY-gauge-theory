import ChargeLimit.ParityUniform
import ChargeLimit.LayerForm

/-! Stationarity removes the free derivative exactly in the true Haar integral on the cube. -/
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
open Chart (Fiber Free seed sq)
variable {A : Tree.Links N} {j₀ : Fin 3}

lemma Fit.stationary_surface (J : Fit η r) (β : ℝ) (c : SU2 → ℝ)
    (hx : ‖X‖ ≤ r/2) (hs : ∀ Z, Free Z → fderiv ℝ wilson X Z = 0) :
    surface r β c X = Real.exp (β * wilson X) * confined r β c X /
      total r (potential (N:=N) β) := by
  rw [surface,confined,slice,← integral_const_mul]
  congr 1
  refine setIntegral_congr_fun (measurable_domain _ _) fun u hu => ?_
  have hh := Brascamp.Mesh.radius J.pos hu
  rw [mem_closedBall,dist_zero_right] at hh
  have ht : ‖X + BoxLaw.embed N u‖ ≤ 1 :=
    (norm_add_le _ _).trans (by linarith only [hx,(embed_norm u).trans hh,J.pos,J.twice,J.W.small])
  rw [layer,phase_physical β ht,hs _ (free _),mul_zero,sub_zero,marked,Pi.mul_apply,boltz,
    neg_sub,sub_eq_add_neg,Real.exp_add,mul_assoc]

lemma Fit.origin_surface (J : Fit η r) (β : ℝ) (c : SU2 → ℝ) (N : ℕ+) :
    surface r β c (0:Chart.Field N) = confined r β c (0:Chart.Field N) /
      total r (potential (N:=N) β) := by
  rw [J.stationary_surface β c (by rw [norm_zero]; exact (half_pos J.pos).le)
    (fun Z _ => wilson_stationary Z),wilson_cold,mul_zero,Real.exp_zero,one_mul]

end ChargeLimit.BoxLaw
