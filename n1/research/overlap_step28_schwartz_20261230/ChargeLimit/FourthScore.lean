import ChargeLimit.FourthProfile
import ChargeLimit.FourthSpin

/-! Oddness of the first centered variation, and the exact reference law at the vacuum. -/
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

def centeredScore (β : ℝ) (Y : Chart.Field N) (u : Flat N) := fderiv ℝ (phase β u) 0 Y

lemma inv_phase (a : Fin 3) (β : ℝ) (u : Flat N) (X : Chart.Field N) :
    phase β (reflect N a u) ((turns N).act (some a) X) = phase β u X := by
  rw [phase,excess,reflected_embed,← map_add,inv_wilson N,inv_wilson N,inv_first,
    inv_haarCost N]
  rfl

lemma phase_zero (β : ℝ) (hu : ‖u‖ ≤ 1) : phase β u 0 = potential β u := by
  rw [phase,excess,zero_add,wilson_cold,sub_zero,wilson_stationary,sub_zero,
    haarCost_eq ((embed_norm u).trans hu)]
  rfl

lemma phase_two (β : ℝ) (u : Flat N) (X : Chart.Field N) :
    ContDiffAt ℝ 2 (phase β u) X := (contDiff_infty.mp (phase_smooth β u) 2).contDiffAt

lemma centeredScore_odd (h : Reversed Y) (β : ℝ) (u : Flat N) :
    centeredScore β Y (reflect N 0 u) = -centeredScore β Y u := by
  have he : fderiv ℝ (phase β (reflect N 0 u)) 0 (-Y) = fderiv ℝ (phase β u) 0 Y := by
    apply (along_first (phase_two _ _ _) _).unique
    apply (along_first (phase_two _ _ _) _).congr_of_eventuallyEq
    filter_upwards with t
    rw [line,zero_add,← show (turns N).act (some 0) Y = -Y from h,
      ← map_smul,inv_phase,line,zero_add]
  rw [map_neg] at he
  exact neg_eq_iff_eq_neg.mp he

lemma phase_physical (β : ℝ) (hu : ‖X + embed N u‖ ≤ 1) :
    phase β u X = energy β (X + embed N u) - β * wilson X -
      β * fderiv ℝ wilson X (embed N u) := by
  rw [phase,excess,haarCost_eq hu,energy]
  unfold wilson
  ring

end ChargeLimit.BoxLaw
