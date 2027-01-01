import ChargeLimit.HaarLaw

/-! The centered transport differential factors through the chart at the identity. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.LocalHaar

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Tree (Vec Mat)
open Chart (link)
open Chart.Coordinates (log ambient)
variable {x y : Links E} {u v : Space E} {a b d : ℝ}

open scoped ContDiff

lemma shift_center (u : Space E) : shift (put u) u = 0 := by
  rw [shift,inv_mul_cancel,get_one]

lemma shift_value (x : Links E) (u : Space E) : shift (put u*x) u = shift x 0 := by
  rw [shift,shift,put_zero,mul_inv_rev,mul_assoc,inv_mul_cancel]

lemma shift_comp (x : Links E) (u : Space E) :
    shift (put u*x) =ᶠ[𝓝 u] shift x ∘ shift (put u) := by
  have h := (continuous_const (y:=(put u)⁻¹) |>.mul (put_cont E)).tendsto u
  simp only [Pi.mul_apply,inv_mul_cancel] at h
  filter_upwards [h.eventually (right E)] with v hv
  change put (get ((put u)⁻¹ * put v)) = (put u)⁻¹ * put v at hv
  rw [Function.comp_apply,shift,shift,shift,hv,mul_inv_rev,mul_assoc]

lemma jac_comp {P : Regular E} (hx : x ∈ P.S) (hu : u ∈ P.U) (ht : put u ∈ P.S) :
    jac (put u*x) u = jac x 0 * jac (put u) u := by
  have hd := (P.transport _ ht u hu).1
  have he : DifferentiableAt ℝ (shift x) (shift (put u) u) := by
    rw [shift_center]
    exact (P.transport x hx 0 (mem_closedBall_self P.pos.le)).1
  rw [jac,(shift_comp x u).fderiv_eq,fderiv_comp u he hd,shift_center,jac,jac]
  rw [← abs_mul]
  exact congrArg abs (LinearMap.det_comp (fderiv ℝ (shift x) 0).toLinearMap
    (fderiv ℝ (shift (put u)) u).toLinearMap)

end ChargeLimit.LocalHaar
