import ChargeLimit.RadialBudget

/-! Reflection identities for arbitrary, possibly nonlinear, cube observables. -/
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

theorem reflected_integral (hr : 0 < r) (a : Fin 3) (F : Flat N → ℝ) :
    (∫ u in domain _ r, F (reflect N a u)) = ∫ u in domain _ r, F u := by
  have h := (preserves N a).setIntegral_preimage_emb
    (reflect N a).measurableEmbedding F (closedBall 0 r)
  rw [reflect_cube _ _ hr] at h
  rw [setIntegral_congr_set (closed_ae hr),setIntegral_congr_set (closed_ae hr)]
  exact h

lemma avg_odd (hr : 0 < r) (β : ℝ) (a : Fin 3)
    (ho : ∀ u, F (reflect N a u) = -F u) :
    avg r β F = 0 := by
  have h := reflected_integral hr a (fun u : Flat N => density (potential β) u * F u)
  simp only [density,invariant,ho,mul_neg,integral_neg] at h
  unfold avg mean moment density
  rw [neg_eq_self.mp h,zero_div]

theorem Region.mono (R : Region L r β) (hf : Regular r F) (hg : Regular r G)
    (he : ∀ u ∈ closedBall 0 r, F u ≤ G u) :
    avg r β F ≤ avg r β G := mean_mono R.pos (R.law N) hf hg he

end ChargeLimit.BoxLaw
