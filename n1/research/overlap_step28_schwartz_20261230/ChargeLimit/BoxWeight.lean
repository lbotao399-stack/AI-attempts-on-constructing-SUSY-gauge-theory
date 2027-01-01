import ChargeLimit.BoxSize

/-! Pointwise comparison of the true Jacobian times the cutoff with its central value. -/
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

def budget (C : Constants) (E : Type) [Fintype E] (ρ : ℝ) :=
  (3+C.L) * (Fintype.card E:ℝ) * ρ

lemma log_cost (Y : Model C A q) (hs : ρ ≤ C.r) (hu : ‖u‖ ≤ ρ) :
    |Real.log (LocalHaar.cosines u) +
      (Real.log (q (put u)) - Real.log (q 1))| ≤ budget C E ρ := by
  have hr := (norm_nonneg _).trans hu
  have ha := hs.trans C.small
  have hp := LocalHaar.log_bound (hu.trans ha)
  have hx : |Real.log (LocalHaar.cosines u)| ≤ 3 * (Fintype.card E:ℝ) * ρ := by
    rw [abs_of_nonpos hp.2]
    refine (neg_le.mp hp.1).trans ((size_upper hu).trans ?_)
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hr ha (by decide)) (by positivity)
  have hh := (Y.weight _ (hu.trans hs)).2.trans
    (mul_le_mul_of_nonneg_left hu (mul_nonneg C.lpos.le (Nat.cast_nonneg _)))
  exact (abs_add_le _ _).trans ((add_le_add hx hh).trans_eq (by unfold budget; ring))

include H Y in
lemma weighted (hs : ρ ≤ C.r) (hu : ‖u‖ ≤ ρ) :
    D.w 0 * q 1 * Real.exp (-budget C E ρ) ≤ D.w u * q (put u) ∧
    D.w u * q (put u) ≤ D.w 0 * q 1 * Real.exp (budget C E ρ) := by
  have hp := D.live
  have hj := LocalHaar.positive ((hu.trans hs).trans C.small)
  have hw := (Y.weight u (hu.trans hs)).1
  have hq := Y.live
  have he := abs_le.mp (log_cost Y hs hu)
  rw [H.jac u]
  constructor
  · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) hw.ne',Real.log_mul hp.ne' hj.ne',
      Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_mul hp.ne' hq.ne',Real.log_exp]
    linarith only [he.1]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) hw.ne',Real.log_mul hp.ne' hj.ne',
    Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_mul hp.ne' hq.ne',Real.log_exp]
  linarith only [he.2]

end ChargeLimit.Saddle
