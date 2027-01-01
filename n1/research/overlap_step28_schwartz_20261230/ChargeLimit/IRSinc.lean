import ChargeLimit.AnnLog

/-! Removing the two powers of the radial variable in the Wilson defect. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Infrared

open Matrix
open Dispersion (Spin Momentum Phase phase defect sine mass energy)
open Screening (offset spin prod)
variable {i j : Fin 4} {r s t : ℝ} {u v : Space}

lemma sinc_smooth : ContDiff ℝ ∞ Real.sinc := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    obtain ⟨p,hp⟩ := (Real.analyticAt_sin (x:=0))
    rw [Real.sinc_eq_dslope]
    exact hp.has_fpower_series_dslope_fslope.analyticAt.contDiffAt
  apply (Real.contDiff_sin.contDiffAt.div contDiffAt_id hx).congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hx] with y hy
  exact Real.sinc_of_ne_zero hy

lemma times (t : ℝ) : t * Real.sinc t = Real.sin t := by
  by_cases h : t = 0
  · simp [h]
  rw [Real.sinc_of_ne_zero h]
  field_simp

def z (r : ℝ) (u : Space) := phase (r • u.ofLp)

def oddPart (r : ℝ) (u : Space) : Momentum :=
  fun i => u i * Real.sinc (r * u i)

def evenPart (r : ℝ) (u : Space) :=
  ∑ i, (u i * Real.sinc (r * u i / 2)) ^ 2 / 2

lemma odd_eq (r : ℝ) (u : Space) : sine (z r u) = r • oddPart r u := by
  funext i
  rw [z,Dispersion.sine_phase,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    oddPart,← mul_assoc,times]

lemma even_eq (r : ℝ) (u : Space) : defect (z r u) = r^2 * evenPart r u := by
  rw [defect,evenPart,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [z,Dispersion.real_phase,Pi.smul_apply,smul_eq_mul]
  have ht := Real.cos_two_mul' (r*u i/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at ht
  rw [ht]
  have hh := Real.sin_sq_add_cos_sq (r*u i/2)
  rw [← times (r*u i/2)] at hh ⊢
  linear_combination -hh

end ChargeLimit.Infrared
