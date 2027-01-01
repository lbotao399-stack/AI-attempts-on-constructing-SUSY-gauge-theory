import ChargeLimit.BoxSize

/-! Conversion of the physical cubic bound to a relative perturbation of the full Gaussian exponent. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Saddle

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open LocalHaar (Space put get)
open Chart (diag hessian)
variable {x : Links E} {u : Space E} {A q : Links E → ℝ} {a t M : ℝ}

open Asymptotic (Phase form cost increment gaussianMass dim normal)
variable {v : Space E} {δ ρ K B L : ℝ}

open Asymptotic (Window)
variable {C : Constants} {G : Geometry} {D : Window E}

variable (H : Fits G ρ D) (Y : Model C A q)

def lower (G : Geometry) (C : Constants) := (G.J * C.K)⁻¹
def drift (G : Geometry) (C : Constants) := C.M / lower G C

lemma lower_pos (G : Geometry) (C : Constants) : 0 < lower G C :=
  inv_pos.mpr (mul_pos G.large C.large)

lemma drift_pos (G : Geometry) (C : Constants) : 0 < drift G C :=
  div_pos C.mpos (lower_pos _ _)

include H Y in
lemma coercive (u : Space E) : lower G C * Asymptotic.size u ≤ quad A u := by
  have he := D.quadratic_le Y.phase u
  rwa [Asymptotic.Window.rate,H.rate,Y.fixed] at he

include H Y in
lemma quadratic_pos (u : Space E) : 0 ≤ quad A u :=
  (mul_nonneg (lower_pos G C).le (Asymptotic.size_nonneg u)).trans (coercive H Y u)

include H Y in
lemma relative (hr : ρ ≤ C.r) (hu : ‖u‖ ≤ ρ) :
    |increment A (put u) - quad A u| ≤ drift G C * ρ * quad A u := by
  have hd := mul_le_mul_of_nonneg_left (coercive H Y u)
    (mul_nonneg (drift_pos G C).le ((norm_nonneg _).trans hu))
  apply (Y.error _ (hu.trans hr)).trans
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu C.mpos.le)
    (Asymptotic.size_nonneg u)).trans (le_trans ?_ hd)
  rw [drift]
  have hl := lower_pos G C
  exact le_of_eq (by field_simp)

include H Y in
lemma zoom_error (hr : ρ ≤ C.r) (ht : 0 < t) (hu : ‖t⁻¹ • u‖ ≤ ρ) :
    |Asymptotic.Window.zoom A t u - quad A u| ≤ drift G C * ρ * quad A u := by
  have he : t^2 * quad A (t⁻¹ • u) = quad A u := by
    rw [homogeneity,inv_pow,mul_inv_cancel_left₀ (pow_ne_zero 2 ht.ne')]
  have h := mul_le_mul_of_nonneg_left (relative H Y hr hu) (sq_nonneg t)
  rwa [← abs_of_nonneg (sq_nonneg t),← abs_mul,mul_sub,he,abs_of_nonneg (sq_nonneg t),
    mul_left_comm (t^2),he] at h

end ChargeLimit.Saddle
