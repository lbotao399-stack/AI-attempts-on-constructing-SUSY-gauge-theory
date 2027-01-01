import ChargeLimit.RatioVacuum

/-! A parameter-free scale for the usable region of the one-loop estimate. -/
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

open Chart (Bounds)
open Chart.Coordinates (Control classical data)
open Forest (linkSq)
open Fluctuation (energy amplitude center)
variable {V : GaugeField N} {D : Bounds c} (T : Control D)

open Gibbs (m peak m_pos cold)
open Fluctuation (scaled)

def width (N : ℕ+) (β : ℝ) := Real.sqrt (((m N:ℝ)+Real.log β)/β)
def errorScale (N : ℕ+) (β : ℝ) := (m N:ℝ) * width N β

lemma width_pos (N : ℕ+) (hb : 1 ≤ β) : 0 < width N β := by
  unfold width
  have hm := m_pos N
  have hl := Real.log_nonneg hb
  positivity

lemma scale_pos (N : ℕ+) (hb : 1 ≤ β) : 0 < errorScale N β := mul_pos (m_pos _) (width_pos _ hb)

lemma width_le (N : ℕ+) (hb : 1 ≤ β) : width N β ≤ errorScale N β :=
  le_mul_of_one_le_left (width_pos _ hb).le (Gibbs.m_one _)

lemma large_width (N : ℕ+) (hb : 1 ≤ β) : β⁻¹ ≤ errorScale N β := by
  have hp := zero_lt_one.trans_le hb
  have hh : β⁻¹ ≤ (m N:ℝ)+Real.log β :=
    (inv_le_one_of_one_le₀ hb).trans ((Gibbs.m_one N).trans (le_add_of_nonneg_right (Real.log_nonneg hb)))
  refine le_trans ?_ (width_le N hb)
  rw [width,Real.le_sqrt (inv_pos.mpr hp).le (by have := Real.log_nonneg hb; positivity),
    pow_two,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hh (inv_pos.mpr hp).le

lemma width_sq (N : ℕ+) (hb : 1 ≤ β) : β * width N β ^ 2 = (m N:ℝ) + Real.log β := by
  have hp := zero_lt_one.trans_le hb
  have hl := Real.log_nonneg hb
  rw [width,Real.sq_sqrt (by positivity),mul_div_cancel₀ _ hp.ne']

def factor (b d : ℝ) := Real.sqrt ((b+1)/d)

lemma factor_pos {b d : ℝ} (hb : 0 < b) (hd : 0 < d) : 0 < factor b d := by
  unfold factor
  positivity

lemma scaled_tail {b d : ℝ} (N : ℕ+) (hb : 0 < b) (hd : 0 < d) (h : 1 ≤ β) :
    Real.exp (b*(m N:ℝ)-d*β*(factor b d*width N β)^2) ≤ β⁻¹ := by
  have he : d*β*(factor b d*width N β)^2 = (b+1)*((m N:ℝ)+Real.log β) := by
    rw [← width_sq N h,mul_pow,factor,Real.sq_sqrt (by positivity)]
    field_simp
  have hp := zero_lt_one.trans_le h
  rw [he,← Real.le_log_iff_exp_le (inv_pos.mpr hp),Real.log_inv]
  linarith only [m_pos N,mul_nonneg hb.le (Real.log_nonneg h)]

end ChargeLimit.Saddle
