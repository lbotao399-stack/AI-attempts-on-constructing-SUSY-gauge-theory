import ChargeLimit.ParityColor
import ChargeLimit.FourthProfile

/-! Exact parity for the nonlinear stationary section and the linear Schur extension by strict minimization. -/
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
open Laplace.Probe (flip)
variable {A : Tree.Links N} {j₀ : Fin 3}

lemma inv_action (c : SU2 → ℝ) (N : ℕ+) : Invariant (action (N:=N) c 0) := by
  intro j X
  rw [Chart.classical,Chart.classical,Tree.wilson,Tree.wilson]
  exact congrArg ((4:ℝ) * ·) (inv_wilson N j X)

lemma inv_flat (L : Bounds c) (j : Spins) (X : Chart.Field N) :
    Chart.diag (action c 0) 0 ((turns N).act j X) = Chart.diag (action c 0) 0 X := by
  have hz : ‖(0:Chart.Field N)‖ ≤ radius L := by simpa using (radius_pos L).le
  have hh := inv_second j 0 X X
  rw [map_zero] at hh
  rw [Chart.diag,Chart.diag,wilson_hess L hz,wilson_hess L hz,hh]

lemma Polarized.lift (h : Polarized A) (L : Bounds c) (ha : ‖A‖ ≤ L.margin) :
    Monochrome (L.lift 0 A) := by
  have hx := L.lift_le L.zero_le ha
  have hh := L.least L.zero_le ha (((turns N).small (some 2) _).trans hx)
    (h.fiber (L.fiber L.zero_le ha))
  rw [inv_action c N] at hh
  unfold Monochrome
  by_contra hn
  linarith only [hh,Bounds.sq_pos hn]

lemma Polarized.extension (h : Polarized A) (L : Bounds c) :
    Monochrome (BoxLaw.extension N A) := by
  have hy := h.fiber (Chart.optimum_mem A)
  have hh := L.variational L.zero_le L.origin hy
  rw [L.identify,inv_flat L] at hh
  change Monochrome (Chart.encode (Forest.optimum N A))
  unfold Monochrome
  by_contra hn
  linarith only [hh,Bounds.sq_pos hn]

lemma extension_bound (L : Bounds c) (A : Tree.Links N) :
    ‖extension N A‖ ≤ (1+L.K) * ‖A‖ := by
  have hh := L.response_bound L.zero_le L.origin (seed N A)
  rw [L.identify] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (Chart.seed_le A)
    (add_pos one_pos L.K_pos).le)

end ChargeLimit.BoxLaw
