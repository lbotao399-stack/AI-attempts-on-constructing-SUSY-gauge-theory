import ChargeLimit.AsymDominated

/-! Exact identification of the rescaled real integral with the localized Haar integral times the dimension power. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Asymptotic

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open LocalHaar (Space put get)
open Chart (diag hessian)
variable {x : Links E} {u : Space E} {A q : Links E → ℝ} {a t M : ℝ}

def damped (A q : Links E → ℝ) (r : ℝ) (x : Links E) :=
  q x * Real.exp (-(r^2 * increment A x))

omit [Fintype E] in
lemma damped_cont (h : Continuous A) (hq : Continuous q) (r : ℝ) :
    Continuous (damped A q r) :=
  hq.mul (continuous_const.mul (h.sub continuous_const)).neg.rexp

namespace Window
variable (D : Window E) (P : Phase A)

def localPart (A q : Links E → ℝ) (r : ℝ) (x : Links E) := D.cut x * damped A q r x

lemma local_cont (h : Continuous A) (hq : Continuous q) (r : ℝ) :
    Continuous (D.localPart A q r) :=
  D.cut_cont.mul (damped_cont h hq r)

lemma dilation (h : Continuous A) (hq : Continuous q) (hr : 0 < r) :
    (∫ u, D.rescaled A q r u) = r^dim E * ∫ x, D.localPart A q r x ∂law E := by
  let F := fun u => D.amp q u * Real.exp (-(r^2 * increment A (put u)))
  change (∫ u, F (r⁻¹ • u)) = _
  rw [Measure.integral_comp_inv_smul,abs_of_pos (pow_pos hr _),smul_eq_mul,
    D.law_eq _ (D.local_cont h hq r) (fun _ hx => D.where_cut (mul_ne_zero_iff.mp hx).1)]
  congr 1
  rw [← integral_indicator measurableSet_closedBall]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  by_cases hu : u ∈ D.U
  · simp only [F,amp,indicator_of_mem hu,factor,localPart,damped,mul_assoc]
  · simp only [F,amp,indicator_of_notMem hu,zero_mul]

end Window

end ChargeLimit.Asymptotic
