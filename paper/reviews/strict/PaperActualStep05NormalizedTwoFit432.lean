import Paper.Wilson
namespace Paper
open Matrix Complex MeasureTheory
noncomputable section
/-- Compensating by any nonzero extracted scalar cancels in the actual author
normalized expectation. No pointwise fermion Pfaffian division. -/
lemma expectation_compensated {N : ℕ+} (β : ℝ) (c : SU2 → ℝ)
    (F : GaugeField (N*2) → Grassmann N) (s : ℂ) (hs : s ≠ 0) :
    expectation β c F =
      (s * latticeIntegral β c F) / (s * latticeIntegral (N:=N) β c (fun _ => 1)) := by
  unfold expectation
  by_cases hz : latticeIntegral (N:=N) β c (fun _ => 1) = 0
  · simp [hz]
  field_simp
/-- Exact normalized numerator comparison; all quantities are genuine integrated
scalars. The lower bound applies to the compensated partition, not individual
fibers. -/
theorem normalized_two_fit_bound (F G z u : ℂ) (d C ε δ : ℝ)
    (hd : 0 < d) (hz : d ≤ ‖z‖) (hu : d ≤ ‖u‖)
    (hG : ‖G‖ ≤ C) (hε : ‖F-G‖ ≤ ε) (hδ : ‖z-u‖ ≤ δ) :
    ‖F/z-G/u‖ ≤ ε/d + C*δ/d^2 := by
  have hz0 : z ≠ 0 := by
    intro h
    simp [h] at hz
    linarith
  have hu0 : u ≠ 0 := by
    intro h
    simp [h] at hu
    linarith
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hε
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  have hC : 0 ≤ C := (norm_nonneg _).trans hG
  have he : F/z-G/u = (F-G)/z + G*(u-z)/(z*u) := by field_simp; ring
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_div,norm_div,norm_mul,norm_mul,norm_sub_rev u z]
  have h1 : ‖F-G‖ / ‖z‖ ≤ ε/d :=
    div_le_div_of_nonneg_left hε0 hd hz |>.trans' (div_le_div_of_nonneg_right hε (norm_nonneg _))
  have h2 : ‖G‖ * ‖z-u‖ / (‖z‖*‖u‖) ≤ C*δ/d^2 := by
    have hden : d^2 ≤ ‖z‖*‖u‖ := by simpa [pow_two] using mul_le_mul hz hu hd.le (norm_nonneg _)
    have hnum := mul_le_mul hG hδ (norm_nonneg _) hC
    exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
      (div_le_div_of_nonneg_left (mul_nonneg hC hδ0) (sq_pos_of_pos hd) hden)
  exact add_le_add h1 h2
open Filter
/-- A strictly positive normalized partition limit supplies one denominator
floor on that cutoff sequence, also for the companion denominator with the
same asymptotic scalar difference. -/
theorem actual_delta_two_fit_floor (z u : ℕ → ℂ) (Δ : ℂ)
    (hΔ : 0 < ‖Δ‖)
    (hz : Tendsto z atTop (nhds Δ))
    (hApprox : Tendsto (fun n => u n-z n) atTop (nhds 0)) :
    ∀ᶠ n in atTop, ‖Δ‖/2 ≤ ‖z n‖ ∧ ‖Δ‖/2 ≤ ‖u n‖ := by
  have hu : Tendsto u atTop (nhds Δ) := by
    have hh := hApprox.add hz
    simpa using hh
  have hzd := hz.norm.eventually (lt_mem_nhds (show ‖Δ‖/2 < ‖Δ‖ by linarith))
  have hud := hu.norm.eventually (lt_mem_nhds (show ‖Δ‖/2 < ‖Δ‖ by linarith))
  filter_upwards [hzd,hud] with n hn hm
  exact ⟨hn.le,hm.le⟩
/-- Fixed observing level followed by cutoff limit, then removal of the
observing error. The cutoff sequence is never reselected for the auxiliary. -/
theorem actual_two_fit_reflected_limit (z : ℕ → ℂ) (L : ℂ)
    (aux : ℕ → ℕ → ℂ) (err : ℕ → ℝ)
    (hz : Tendsto z atTop (nhds L))
    (herr : Tendsto err atTop (nhds 0))
    (haux : ∀ t n, 0 ≤ (aux t n).re ∧ (aux t n).im = 0)
    (hApprox : ∀ t ε, 0 < ε → ∀ᶠ n in atTop, ‖z n-aux t n‖ ≤ err t + ε) :
    0 ≤ L.re ∧ L.im = 0 := by
  have hr : Tendsto (fun n => (z n).re) atTop (nhds L.re) := continuous_re.continuousAt.tendsto.comp hz
  have hi : Tendsto (fun n => |(z n).im|) atTop (nhds |L.im|) :=
    continuous_im.continuousAt.tendsto.comp hz |>.abs
  have hre (ε : ℝ) (hε : 0 < ε) : -ε ≤ L.re := by
    obtain ⟨t,ht⟩ := (herr.eventually (gt_mem_nhds (show (0:ℝ) < ε/2 by positivity))).exists
    apply ge_of_tendsto hr
    filter_upwards [hApprox t (ε/2) (by positivity)] with n hn
    have hh := (Complex.abs_re_le_norm (z n-aux t n)).trans hn
    rw [sub_re] at hh
    have hlow := (abs_le.mp hh).1
    linarith [(haux t n).1]
  have him (ε : ℝ) (hε : 0 < ε) : |L.im| ≤ ε := by
    obtain ⟨t,ht⟩ := (herr.eventually (gt_mem_nhds (show (0:ℝ) < ε/2 by positivity))).exists
    apply le_of_tendsto hi
    filter_upwards [hApprox t (ε/2) (by positivity)] with n hn
    have hh := (Complex.abs_im_le_norm (z n-aux t n)).trans hn
    rw [sub_im,(haux t n).2,sub_zero] at hh
    linarith
  constructor
  · by_contra hn
    have h := hre (-L.re/2) (by linarith)
    linarith
  · apply abs_eq_zero.mp
    apply le_antisymm _ (abs_nonneg _)
    by_contra hn
    have h := him (|L.im|/2) (by linarith)
    linarith
#print axioms actual_two_fit_reflected_limit
#print axioms actual_delta_two_fit_floor
#print axioms expectation_compensated
#print axioms normalized_two_fit_bound
end
end Paper
