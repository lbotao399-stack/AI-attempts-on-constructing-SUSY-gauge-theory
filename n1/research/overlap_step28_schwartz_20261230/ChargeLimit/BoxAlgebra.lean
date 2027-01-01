import ChargeLimit.BoxPower

/-! Elementary conversion of two additive tail inequalities into an absolute logarithmic error. -/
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

variable {x₀ y₀ d z : ℝ}

lemma one_side (hx : 0 < x₀) (hy : 0 < y₀) (hz : 0 ≤ z) (hs : z ≤ 1/2)
    (h : x₀ * (1-z) ≤ y₀ * Real.exp d) :
    Real.log x₀ - Real.log y₀ ≤ d + 2*z := by
  have hp : 0 < 1-z := by linarith
  have hh := Real.log_le_log (mul_pos hx hp) h
  rw [Real.log_mul hx.ne' hp.ne',Real.log_mul hy.ne' (Real.exp_pos _).ne',Real.log_exp] at hh
  linarith only [hh,log_minus hz hs]

lemma two_sides (hx : 0 < x₀) (hy : 0 < y₀) (hz : 0 ≤ z) (hs : z ≤ 1/2)
    (hi : x₀ ≤ y₀ * Real.exp d + z*x₀)
    (lo : y₀ * Real.exp (-d) ≤ x₀ + y₀ * Real.exp (-d)*z) :
    |Real.log x₀ - Real.log y₀| ≤ d + 2*z := by
  have hl : y₀ * (1-z) ≤ x₀ * Real.exp d := by
    rw [Real.exp_neg] at lo
    rw [← div_le_iff₀ (Real.exp_pos d),div_eq_mul_inv]
    linarith only [lo]
  rw [abs_sub_le_iff]
  exact ⟨one_side hx hy hz hs (by linarith only [hi]),one_side hy hx hz hs hl⟩

end ChargeLimit.Saddle
