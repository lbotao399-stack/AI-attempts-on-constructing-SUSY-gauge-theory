import Price

noncomputable section
namespace Overlap.GaugeIncidence
set_option maxHeartbeats 1000000

open Filter Topology

variable {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]

theorem factor_check (x y z : V) {e f : ℝ} (h : ‖x - y‖ ≤ e) (k : ‖x - z‖ ≤ f) :
    ‖y - z‖ ≤ e + f := by
  rw [← dist_eq_norm] at h k ⊢
  rw [dist_comm] at h
  exact (dist_triangle y x z).trans (add_le_add h k)

/-- Replace all coefficients jointly before changing the starting point. -/
theorem full_output_price (x : W) (literal columns physical : V) (T : V → W)
    (C e f g : ℝ) (hC : 0 ≤ C)
    (lip : ∀ v w, ‖T v - T w‖ ≤ C * ‖v - w‖)
    (h : ‖x - T literal‖ ≤ e)
    (hb : ‖literal - columns‖ ≤ f) (hs : ‖columns - physical‖ ≤ g) :
    ‖x - T physical‖ ≤ e + C * f + C * g :=
  restore_sites x (T physical) (T literal) (T columns) h
    ((lip literal columns).trans (mul_le_mul_of_nonneg_left hb hC))
    ((lip columns physical).trans (mul_le_mul_of_nonneg_left hs hC))

theorem keep_output (x y : ℕ → V) (v : V) (e : ℕ → ℝ)
    (hy : Tendsto y atTop (𝓝 v)) (he : Tendsto e atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ‖x n - y n‖ ≤ e n) :
    Tendsto x atTop (𝓝 v) := by
  have hd : Tendsto (fun n => x n - y n) atTop (𝓝 0) :=
    squeeze_zero_norm' h he
  simpa using hd.add hy

theorem terminal_calibration (r : V) (k : V) (w : V) :
    (r + k) - (w + k) = r - w := by abel

theorem scalar_restore (r O G ν n : V) (h : r = O - n + G + ν) :
    (r + n) - O = G + ν := by
  rw [h]
  abel

theorem signed_price (x y : V) (e : ℝ) (h : ‖x - y‖ ≤ e) :
    ‖-x - -y‖ ≤ e := by
  rw [neg_sub_neg, norm_sub_rev]
  exact h

#print axioms Overlap.GaugeIncidence.factor_check
#print axioms Overlap.GaugeIncidence.full_output_price
#print axioms Overlap.GaugeIncidence.keep_output
#print axioms Overlap.GaugeIncidence.terminal_calibration
#print axioms Overlap.GaugeIncidence.scalar_restore
#print axioms Overlap.GaugeIncidence.signed_price

end Overlap.GaugeIncidence
