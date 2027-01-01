import ChargeLimit.RadialBudget

/-! Antisymmetric exponentials as Poincaré tests, and the even weight they control. -/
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

def twins (x : ℝ) := Real.exp x + Real.exp (-x)
def pulse (x : ℝ) := Real.exp x - Real.exp (-x)

lemma twins_pos (x : ℝ) : 0 < twins x := add_pos (Real.exp_pos _) (Real.exp_pos _)

lemma twins_ge (x : ℝ) : Real.exp |x| ≤ twins x := by
  rw [twins]
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  rw [abs_of_nonpos h]
  exact le_add_of_nonneg_left (Real.exp_pos _).le

lemma twins_le (x : ℝ) : twins x ≤ 2 * Real.exp |x| := by
  rw [twins,two_mul]
  exact add_le_add (Real.exp_le_exp.mpr (le_abs_self _))
    (Real.exp_le_exp.mpr (neg_le_abs _))

lemma pulse_neg (x : ℝ) : pulse (-x) = -pulse x := by simp [pulse]

lemma pulse_sq (x : ℝ) : pulse x * pulse x = twins (2*x) - 2 := by
  rw [pulse,twins,two_mul,neg_add,Real.exp_add,Real.exp_add]
  have h : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  linarith only [h]

lemma twins_sq (x : ℝ) : twins x ^ 2 ≤ 2 * twins (2*x) := by
  rw [twins,twins,two_mul x,neg_add,Real.exp_add,Real.exp_add]
  linarith only [sq_nonneg (Real.exp x - Real.exp (-x))]

lemma pulse_diff (x : ℝ) : HasDerivAt pulse (twins x) x := by
  unfold pulse twins
  simpa [Pi.sub_def] using!
    (Real.hasDerivAt_exp x).sub (hasDerivAt_id' x).neg.exp

lemma pulse_smooth : ContDiff ℝ 1 pulse := by unfold pulse; fun_prop

lemma pulse_partial (hf : DifferentiableAt ℝ F u) (s : ℝ) (i : I N) :
    partialAt (fun x => pulse (s*F x)) i u = twins (s*F u) * s * partialAt F i u := by
  have h := (pulse_diff (s*F u)).comp_hasFDerivAt u (hf.hasFDerivAt.const_mul s)
  simp only [Function.comp_def] at h
  unfold partialAt
  rw [h.fderiv,smul_apply,smul_apply,
    smul_eq_mul,smul_eq_mul,mul_assoc]

lemma pulse_cost (hf : DifferentiableAt ℝ F u) (s : ℝ) :
    Brascamp.Mesh.cost (fun _ => 1) (fun x => pulse (s*F x)) u =
      (twins (s*F u)*s)^2 * Brascamp.Mesh.cost (fun _ => 1) F u := by
  simp only [Brascamp.Mesh.cost,pulse_partial hf,one_mul,Finset.mul_sum,mul_pow]

end ChargeLimit.BoxLaw
