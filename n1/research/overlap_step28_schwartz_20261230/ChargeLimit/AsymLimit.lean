import ChargeLimit.AsymExterior

/-! The full compact Laplace principle with its Gaussian prefactor, for real continuous amplitudes of either sign. -/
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

namespace Window
variable (D : Window E) (P : Phase A)

include P in
theorem full (hq : Continuous q) :
    Tendsto (fun r : ℝ => r^dim E * ∫ x, damped A q r x ∂law E)
      atTop (𝓝 (D.w 0 * q 1 * gaussianMass A)) := by
  have h := (D.interior P hq).add (D.exterior P hq)
  rw [add_zero] at h
  refine h.congr' (Eventually.of_forall fun r => ?_)
  have h1 : Integrable (damped A q r) (law E) :=
    (damped_cont P.cont hq r).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (D.localPart A q r) (law E) :=
    (D.local_cont P.cont hq r).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [outside,integral_sub h1 h2,mul_sub,add_sub_cancel]

include P in
theorem laplace (hq : Continuous q) :
    Tendsto (fun β : ℝ => (Real.sqrt β)^dim E * Real.exp (β*A 1) *
      ∫ x, q x * Real.exp (-β * A x) ∂law E)
      atTop (𝓝 (D.w 0 * q 1 * gaussianMass A)) := by
  refine ((D.full P hq).comp Real.tendsto_sqrt_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with β hb
  rw [Function.comp_apply,mul_assoc]
  apply congrArg ((Real.sqrt β)^dim E * ·)
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [damped,Real.sq_sqrt hb.le,increment,mul_left_comm (Real.exp _),← Real.exp_add]
  congr 2
  ring

end Window

end ChargeLimit.Asymptotic
