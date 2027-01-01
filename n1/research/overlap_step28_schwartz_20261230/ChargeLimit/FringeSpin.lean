import ChargeLimit.SealSetup

/-! The color symmetry holds for the entire translated family. It preserves each Haar middle-angle factor. -/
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

def Invariant (P : Chart.Field N → ℝ) : Prop :=
  ∀ j : Spins, ∀ X, P ((turns N).act j X) = P X

lemma inv_barrier (N : ℕ+) : Invariant (barrier (N:=N)) := by
  intro j X
  refine Finset.sum_congr rfl fun e _ => ?_
  change -Real.log (Real.cos (Laplace.Probe.flip j _ _)) = _
  unfold Laplace.Probe.flip
  split <;> simp

lemma inv_boltz (β : ℝ) (N : ℕ+) : Invariant (boltz (energy (N:=N) β)) := by
  intro j X
  rw [boltz,energy,inv_barrier N,Laplace.Probe.turn_field,Thermal.Model.action_rotate]
  rfl

lemma inv_cutoff (h : IsCutoff c) (N : ℕ+) : Invariant (cutoff (N:=N) c) := by
  have he (X : Chart.Field N) : cutoff c X = wilsonWeight 0 c (Chart.field X) := by
    rw [Laplace.weight_eq 0 h,zero_mul,Real.exp_zero,one_mul,cutoff]
  intro j X
  rw [he,he,Laplace.Probe.turn_field]
  exact (wilsonFamily N 0 h).invariant _ _

lemma inv_marked (h : IsCutoff c) (β : ℝ) (N : ℕ+) :
    Invariant (marked (N:=N) β c) := by
  intro j X
  rw [marked,Pi.mul_apply,Pi.mul_apply,inv_boltz β N,inv_cutoff h N]

theorem Invariant.slice (h : Invariant P) (hr : 0 < r) :
    Invariant (BoxLaw.slice r P) := by
  rintro (_|a) X
  · have he : (turns N).act none X = X := by
      funext i
      change Laplace.Probe.flip none i.2 (X i) = X i
      simp [Laplace.Probe.flip]
    rw [he]
  let Y := (turns N).act (some a) X
  have he := (preserves N a).setIntegral_preimage_emb
    (reflect N a).measurableEmbedding (fun u => P (Y + embed N u)) (closedBall 0 r)
  rw [reflect_cube _ _ hr] at he
  unfold BoxLaw.slice
  rw [setIntegral_congr_set (closed_ae hr),setIntegral_congr_set (closed_ae hr)]
  simpa only [Y,reflected_embed,← map_add,h _ _] using! he.symm

end ChargeLimit.BoxLaw
