import ChargeLimit.BoxGaussian
import ChargeLimit.BoxWeight

/-! Controlling Gaussian volume distortion per free link for both signs of the quadratic perturbation. -/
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

def expense (G : Geometry) (C : Constants) := (3+C.L) + 3*drift G C

lemma expense_pos (G : Geometry) (C : Constants) : 0 < expense G C :=
  add_pos (add_pos (by norm_num) C.lpos) (mul_pos (by norm_num) (drift_pos G C))

lemma log_minus {z : ℝ} (hz : 0 ≤ z) (hl : z ≤ 1/2) :
    -2*z ≤ Real.log (1-z) := by
  have hp : 0 < 1-z := by linarith
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hp)
  rw [le_sub_comm,inv_le_iff_one_le_mul₀ hp]
  nlinarith

lemma power_hi (E : Type) [Fintype E] (hr : 0 < ρ) (hd : drift G C*ρ ≤ 1/2) :
    budget C E ρ + power E (1-drift G C*ρ) ≤ expense G C * (Fintype.card E:ℝ) * ρ := by
  have hh := mul_le_mul_of_nonneg_left (log_minus (mul_pos (drift_pos G C) hr).le hd)
    (by positivity : (0:ℝ) ≤ 3/2 * (Fintype.card E:ℝ))
  unfold budget power expense
  linarith only [hh]

lemma power_lo (E : Type) [Fintype E] (G : Geometry) (C : Constants) (hr : 0 < ρ) :
    -(expense G C * (Fintype.card E:ℝ) * ρ) ≤ -budget C E ρ + power E (1+drift G C*ρ) := by
  have hp := mul_pos (drift_pos G C) hr
  have hl := Real.log_le_sub_one_of_pos (add_pos one_pos hp)
  have hh := mul_le_mul_of_nonneg_left
    (show Real.log (1+drift G C*ρ) ≤ 2 * (drift G C*ρ) by linarith)
    (by positivity : (0:ℝ) ≤ 3/2 * (Fintype.card E:ℝ))
  unfold budget power expense
  linarith only [hh]

lemma half_cost (E : Type) [Fintype E] (C : Constants) (hr : 0 < ρ) :
    -budget C E ρ + power E (1/2) ≤ 3 * (Fintype.card E:ℝ) := by
  have hp := C.lpos
  have he : 0 ≤ budget C E ρ := by unfold budget; positivity
  have hl : -(1:ℝ) ≤ Real.log (1/2) := by
    convert! (log_minus (z:=1/2) (by norm_num) le_rfl) using 1 <;> norm_num
  unfold power
  linarith only [he,Nat.cast_nonneg (α:=ℝ) (Fintype.card E),
    mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) (Fintype.card E))]

end ChargeLimit.Saddle
