import ChargeLimit.FourthAngle

/-! Action invariance and its differentiated forms on the whole chart. -/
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

lemma inv_wilson (N : ℕ+) : Invariant (wilson (N:=N)) := by
  intro j X
  rw [wilson,Laplace.Probe.turn_field,Thermal.Model.action_rotate]
  rfl

lemma inv_haarCost (N : ℕ+) : Invariant (haarCost (N:=N)) := by
  intro j X
  refine Finset.sum_congr rfl fun e _ => ?_
  change angleCost (Laplace.Probe.flip j _ _) = _
  unfold Laplace.Probe.flip
  split <;> simp [angleCost_even]

lemma wilson_cold (N : ℕ+) : wilson (0:Chart.Field N) = 0 := by
  have h := Bounds.zero_action (fun _ => 1) N
  rw [Chart.classical,Tree.wilson] at h
  unfold wilson
  linarith only [h]

lemma wilson_stationary (Y : Chart.Field N) : fderiv ℝ wilson 0 Y = 0 :=
  (inv_wilson N).stationary (ordinary _) Y

lemma inv_first (j : Spins) (X Y : Chart.Field N) :
    fderiv ℝ wilson ((turns N).act j X) ((turns N).act j Y) = fderiv ℝ wilson X Y := by
  apply (along_first (ordinary _) _).unique
  apply (along_first (ordinary _) _).congr_of_eventuallyEq
  filter_upwards with t
  rw [line,← map_smul,← map_add,inv_wilson N,line]

lemma inv_second (j : Spins) (X Y Z : Chart.Field N) :
    hessian wilson ((turns N).act j X) ((turns N).act j Y) ((turns N).act j Z) =
      hessian wilson X Y Z := by
  apply (along_second (ordinary _) _ _).unique
  apply (along_second (ordinary _) _ _).congr_of_eventuallyEq
  filter_upwards with t
  rw [line,← map_smul,← map_add,inv_first,line]

def Reversed (Y : Chart.Field N) : Prop := (turns N).act (some 0) Y = -Y

lemma Reversed.scale (h : Reversed Y) (t : ℝ) : Reversed (t • Y) := by
  unfold Reversed at *
  rw [map_smul,h,smul_neg]

lemma Reversed.sub (h : Reversed Y) (g : Reversed Z) : Reversed (Y-Z) := by
  unfold Reversed at *
  rw [map_sub,h,g,neg_sub_neg,neg_sub]

end ChargeLimit.BoxLaw
