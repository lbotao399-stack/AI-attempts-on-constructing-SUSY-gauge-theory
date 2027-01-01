import ChargeLimit.FringeTile

/-! Smooth ambient representatives, agreeing on the entire open chart around the joint support. -/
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

def jacobian (X : Chart.Field N) := ∏ e : TreeHaar.Free N, Real.cos (X (mid e))
def plain (β : ℝ) (X : Chart.Field N) := Real.exp (-β * wilson X) * jacobian X
def dressed (β : ℝ) (c : SU2 → ℝ) : Chart.Field N → ℝ := plain β * cutoff c

lemma eq_jacobian (hx : ‖X‖ ≤ 1) : Real.exp (-barrier X) = jacobian X := by
  rw [barrier,← Finset.sum_neg_distrib,Real.exp_sum,jacobian]
  exact Finset.prod_congr rfl fun e _ => by rw [neg_neg,Real.exp_log (cos_pos hx e)]

lemma eq_plain (hx : ‖X‖ ≤ 1) (β : ℝ) : plain β X = boltz (energy β) X := by
  rw [plain,← eq_jacobian hx,← Real.exp_add,boltz,energy,neg_add,neg_mul,wilson]

lemma plain_germ (hx : ‖X‖ < 1) (β : ℝ) :
    plain β =ᶠ[𝓝 X] boltz (energy β) :=
  (continuous_norm.continuousAt.eventually (gt_mem_nhds hx)).mono fun _ hy =>
    eq_plain (le_of_lt hy) β

lemma dressed_germ (hx : ‖X‖ < 1) (β : ℝ) (c : SU2 → ℝ) :
    dressed β c =ᶠ[𝓝 X] marked β c :=
  (plain_germ hx β).mul (EventuallyEq.refl _ _)

lemma Tiles.middle (h : Tiles c M) (hx : ‖X‖ ≤ 1) (e : TreeHaar.Free N) :
    Jet (fun Y => Real.cos (Y (mid e))) X (Real.cos (X (mid e))) M := by
  let T : Chart.Field N →L[ℝ] ℝ := ContinuousLinearMap.proj (mid e)
  have ht : ‖T‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro Y
    rw [one_mul]
    exact norm_le_pi_norm Y (mid e)
  exact Jet.read ht (g:=Real.cos) (h.cos _ (middle_bound hx e))

end ChargeLimit.BoxLaw
