import ChargeLimit.GaussTransport

/-! The Hessian determinant is positive and the absolute Jacobian is its inverse square root. -/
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

namespace Gaussian
open Module LinearMap.BilinForm
open LocalHaar (Space)

variable {T : Space E ≃ₗ[ℝ] Space E}

namespace Frame

lemma congruence (h : Frame A T) :
    determinant A * (LinearMap.det T.toLinearMap)^2 = 1 := by
  have he : toMatrix (basis E) ((bilinear A).comp T.toLinearMap T.toLinearMap) = 1 := by
    ext i j
    rw [toMatrix_apply,comp_apply,Matrix.one_apply]
    exact h i j
  have hd := congrArg Matrix.det he
  rw [toMatrix_comp (basis E),Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,
    LinearMap.det_toMatrix,Matrix.det_one] at hd
  unfold determinant matrix
  linarith only [hd]

lemma det_pos (h : Frame A T) : 0 < determinant A := by
  have hp : 0 < determinant A * (LinearMap.det T.toLinearMap)^2 := by rw [h.congruence]; norm_num
  exact pos_of_mul_pos_left hp (sq_nonneg _)

lemma jacobian (h : Frame A T) :
    |LinearMap.det T.toLinearMap| = (Real.sqrt (determinant A))⁻¹ := by
  have h1 := congrArg Real.sqrt h.congruence
  rw [Real.sqrt_mul h.det_pos.le,Real.sqrt_sq_eq_abs,Real.sqrt_one] at h1
  exact eq_inv_of_mul_eq_one_right h1

end Frame

end Gaussian

end ChargeLimit.Asymptotic
