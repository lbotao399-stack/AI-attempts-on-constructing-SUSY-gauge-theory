import ChargeLimit.RatioBound

/-! Two sufficient scales for varying-period absolute and per-link one-loop errors. -/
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

open Fluctuation (gaugeLoop signedLoop pf)
open Asymptotic (Window)

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ+} {B w : ι → ℝ}
  {U : (i : ι) → GaugeField (n i)}

lemma logs (k : ℕ) :
    Tendsto (fun x : ℝ => Real.log x ^ k / x) atTop (𝓝 0) := by
  simpa only [Real.rpow_natCast,Real.rpow_one] using
    (isLittleO_log_rpow_rpow_atTop (k:ℝ) (show (0:ℝ) < 1 by norm_num)).tendsto_div_nhds_zero

theorem width_limit (hb : Tendsto B l atTop)
    (hm : Tendsto (fun i => (m (n i):ℝ) / B i) l (𝓝 0)) :
    Tendsto (fun i => width (n i) (B i)) l (𝓝 0) := by
  have h := (hm.add ((logs 1).comp hb)).sqrt
  simpa only [Function.comp_def,Pi.add_apply,pow_one,← add_div,zero_add,Real.sqrt_zero,width] using h

lemma cube_mix {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x^2 * (x+y) ≤ 2*x^3 + y^3 := by
  rcases le_total x y with h|h
  · linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx h 2) hy,pow_nonneg hx 3]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg x),pow_nonneg hy 3]

lemma scale_square (N : ℕ+) (hb : 1 ≤ β) :
    errorScale N β ^ 2 ≤ 2 * ((m N:ℝ)^3 / β) + Real.log β^3 / β := by
  have hp := zero_lt_one.trans_le hb
  have hl := Real.log_nonneg hb
  rw [errorScale,mul_pow,width,Real.sq_sqrt (by positivity),← mul_div_assoc,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (cube_mix (m_pos N).le hl) hp.le

theorem scale_limit (hb : Tendsto B l atTop)
    (hm : Tendsto (fun i => (m (n i):ℝ)^3 / B i) l (𝓝 0)) :
    Tendsto (fun i => errorScale (n i) (B i)) l (𝓝 0) := by
  have h := ((hm.const_mul 2).add ((logs 3).comp hb)).sqrt
  simp only [mul_zero,zero_add,Real.sqrt_zero] at h
  have he := hb.eventually (eventually_ge_atTop (1:ℝ))
  refine squeeze_zero' (he.mono fun i hi => (scale_pos _ hi).le) ?_ h
  filter_upwards [he] with i hi
  exact (Real.sqrt_sq (scale_pos _ hi).le).symm.trans_le (Real.sqrt_le_sqrt (scale_square _ hi))

end ChargeLimit.Saddle
