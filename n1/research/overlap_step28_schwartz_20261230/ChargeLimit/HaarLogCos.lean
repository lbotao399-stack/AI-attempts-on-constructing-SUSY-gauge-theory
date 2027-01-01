import ChargeLimit.HaarCosine

/-! A quadratic one-sided bound for the logarithmic Haar correction on each link. -/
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

variable {g : SU2} {w z : Vec}

lemma cos_floor (s : ℝ) : 1 - s^2/2 ≤ Real.cos s := by
  have he := Real.sin_sq_le_sq (x:=s/2)
  have hh := Real.cos_two_mul' (s/2)
  rw [mul_div_cancel₀ s (by norm_num : (2:ℝ) ≠ 0)] at hh
  linarith only [he,hh,Real.sin_sq_add_cos_sq (s/2)]

lemma log_cos {s : ℝ} (hs : |s| ≤ 1) :
    0 < Real.cos s ∧ -s^2 ≤ Real.log |Real.cos s| ∧ Real.log |Real.cos s| ≤ 0 := by
  have hl := cos_floor s
  have hc : 1/2 ≤ Real.cos s := by nlinarith only [hl,hs,sq_abs s,abs_nonneg s]
  have hp : 0 < Real.cos s := by linarith
  rw [abs_of_pos hp]
  refine ⟨hp,le_trans ?_ (Real.one_sub_inv_le_log_of_pos hp),Real.log_nonpos hp.le (Real.cos_le_one _)⟩
  rw [le_sub_comm,inv_le_iff_one_le_mul₀ hp]
  linarith only [hl,mul_le_mul_of_nonneg_right hc (sq_nonneg s)]

lemma site_bound (h : ‖w‖ ≤ 1) :
    0 < value (link w) w ∧ -(w 1)^2 ≤ siteLog w ∧ siteLog w ≤ 0 := by
  have he := log_cos (s:=w 1) (by rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm w _).trans h)
  rw [siteLog,one_jac]
  exact ⟨abs_pos.mpr he.1.ne',he.2⟩

end ChargeLimit.LocalHaar
