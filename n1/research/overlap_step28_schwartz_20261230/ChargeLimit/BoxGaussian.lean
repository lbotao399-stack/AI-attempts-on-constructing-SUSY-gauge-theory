import ChargeLimit.BoxPhase
import ChargeLimit.BoxMass

/-! A Gaussian comparison after scaling and a quantitative estimate outside the smaller box. -/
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

def loss (G : Geometry) (C : Constants) := lower G C * G.p^2 / 2

lemma loss_pos (G : Geometry) (C : Constants) : 0 < loss G C :=
  half_pos (mul_pos (lower_pos G C) (pow_pos G.core _))

include H Y in
lemma squeeze (hr : ρ ≤ C.r) (ht : 0 < t) (hu : ‖t⁻¹ • u‖ ≤ ρ) :
    heat A (1+drift G C*ρ) u ≤ Real.exp (-Asymptotic.Window.zoom A t u) ∧
    Real.exp (-Asymptotic.Window.zoom A t u) ≤ heat A (1-drift G C*ρ) u := by
  have he := abs_le.mp (zoom_error H Y hr ht hu)
  simp only [heat,Real.exp_le_exp]
  constructor <;> linarith only [he.1,he.2]

include H Y in
lemma outside (hr : 0 < ρ) (ht : 0 < t) (hu : G.p*ρ ≤ ‖t⁻¹ • u‖) :
    heat A (1+drift G C*ρ) u ≤
      Real.exp (-(loss G C * t^2 * ρ^2)) * heat A (1/2) u := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),le_inv_mul_iff₀ ht] at hu
  have h₁ := (pow_le_pow_left₀ (mul_pos ht (mul_pos G.core hr)).le hu 2).trans (size_lower u)
  have h₂ := (mul_le_mul_of_nonneg_left h₁ (lower_pos G C).le).trans (coercive H Y u)
  have h₃ := mul_nonneg (mul_pos (drift_pos G C) hr).le (quadratic_pos H Y u)
  rw [heat,heat,← Real.exp_add,Real.exp_le_exp,loss]
  linarith only [h₂,h₃]

end ChargeLimit.Saddle
