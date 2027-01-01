import ChargeLimit.VolumeLower

/-! The logarithmic volume cost at the thermal length is three halves per free link. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Gibbs

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

namespace Volume
open Tree (Vec)
open Chart (link)
open Chart.Coordinates (log link_continuous)
variable {a b J K : ℝ}

lemma radius (hb : 0 < β) (hr : 0 < r) (hs : β*r^2 = 1) :
    Real.log β + 2 * Real.log r = 0 := by
  have h := congrArg Real.log hs
  rw [Real.log_mul hb.ne' (pow_pos hr _).ne',Real.log_pow,Real.log_one] at h
  simpa using h

lemma log_scale {l u : ℝ} (hb : 0 < β) (hr : 0 < r) (hs : β*r^2 = 1)
    (hl : 0 < l) (hu : 0 < u) (h : l*r^3 ≤ mass r ∧ mass r ≤ u*r^3) :
    |Real.log (mass r) + 3/2 * Real.log β| ≤ |Real.log l| + |Real.log u| := by
  have he := radius hb hr hs
  have h1 := Real.log_le_log (mul_pos hl (pow_pos hr _)) h.1
  have h2 := Real.log_le_log (mass_pos hr) h.2
  rw [Real.log_mul hl.ne' (pow_pos hr _).ne',Real.log_pow] at h1
  rw [Real.log_mul hu.ne' (pow_pos hr _).ne',Real.log_pow] at h2
  norm_num at h1 h2
  rw [abs_le]
  constructor <;> linarith [abs_nonneg (Real.log l),abs_nonneg (Real.log u),
    neg_le_abs (Real.log l),le_abs_self (Real.log u)]

theorem thermal_scale : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ β : ℝ in atTop, ∀ r : ℝ,
    0 < r → β*r^2 = 1 → |Real.log (mass r) + 3/2 * Real.log β| ≤ C := by
  obtain ⟨d,l,u,hd,hl,hu,h⟩ := cubic_mass
  refine ⟨_,add_nonneg (abs_nonneg (Real.log l)) (abs_nonneg (Real.log u)),?_⟩
  filter_upwards [Laplace.scales hd] with β hβ
  obtain ⟨hb,a,ha,he,hg⟩ := hβ
  intro r hr hs
  have hx : r^2 = a^2 := mul_left_cancel₀ hb.ne' (hs.trans hg.symm)
  have hr' : r ≤ a := le_of_sq_le_sq hx.le ha.le
  exact log_scale hb hr hs hl hu (h _ hr (hr'.trans he))

end Volume

end ChargeLimit.Gibbs
