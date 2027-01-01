import ChargeLimit.MatchRate
import ChargeLimit.LimitScale

/-! An explicit sufficient condition on the volume alone. No relation with the speed at which the probe vanishes is used. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Saddle.Matching

open Gibbs (m m_pos)
open Fluctuation (shift signedShift rateShift signedRateShift gaugeForm signedForm pf)
open Laplace.Probe (extent m_one length_le)
open Chart.Coordinates (total_small total_nonneg)
open ComplexLink (length_norm length_scale length_sq length_nonneg)
variable {N : ℕ+} {β r R δ a s t u C K B : ℝ} {c : SU2 → ℝ} {A : Tree.Links N}
variable {ι : Type*} {l : Filter ι} {n : ι → ℕ+} {b τ : ι → ℝ}
  {X : (i : ι) → Tree.Links (n i)}


lemma mix {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x^14 * (x+y) ≤ 2*x^15 + y^15 := by
  rcases le_total x y with h|h
  · linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx h 14) hy,pow_nonneg hx 15]
  linarith only [mul_le_mul_of_nonneg_left h (pow_nonneg hx 14),pow_nonneg hy 15]

lemma size_sq (N : ℕ+) (hb : 1 ≤ β) :
    size N β ^ 2 ≤ 2 * ((m N:ℝ)^15 / β) + Real.log β ^ 15 / β := by
  have hp := zero_lt_one.trans_le hb
  have hl := Real.log_nonneg hb
  have he : size N β = (m N:ℝ)^7 * width N β := by rw [size,errorScale]; ring
  rw [he,mul_pow,width,Real.sq_sqrt (by positivity),← mul_div_assoc,← mul_div_assoc,
    ← add_div,← pow_mul]
  exact div_le_div_of_nonneg_right (mix (m_pos N).le hl) hp.le

theorem shrinking (hb : Tendsto b l atTop)
    (hm : Tendsto (fun i => (m (n i):ℝ)^15 / b i) l (𝓝 0)) :
    Tendsto (fun i => balance (n i) (b i)) l (𝓝 0) := by
  have h := ((hm.const_mul 2).add ((logs 15).comp hb)).sqrt
  simp only [mul_zero,zero_add,Real.sqrt_zero] at h
  have he := hb.eventually (eventually_ge_atTop (1:ℝ))
  refine Tendsto.rpow_const_nhds_zero (f:=fun i => size (n i) (b i)) ?_ (by norm_num : (0:ℝ) < 1/3)
  refine squeeze_zero' (he.mono fun i hi => (size_pos _ hi).le) ?_ h
  filter_upwards [he] with i hi
  exact (Real.sqrt_sq (size_pos _ hi).le).symm.trans_le (Real.sqrt_le_sqrt (size_sq _ hi))

end ChargeLimit.Saddle.Matching
