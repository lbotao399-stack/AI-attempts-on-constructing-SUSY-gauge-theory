import TargetReconstruction.Energy.Slope.Half

/-! Port to Lean 4.32 of `n1/research/overlap_energy_selection_20261231/SlopeSelection/Weight.lean` (#2368, Guo Shaoyang, assisted by GPT-6.3 Astra).

 Choose a closest point on each shifted interval. A singular pole
weight then costs two rays even if the pole is arbitrarily near the base. -/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped BigOperators ENNReal Interval ComplexConjugate

namespace SlopeSelection

open Metric Recon.Moment
open Complex (I)

variable {l r k a b : ℝ} {ξ : ℝ → ℝ} {z : ℂ}

theorem weight_cont (ne : ∀ x ∈ Icc l r, (x : ℂ) ≠ z) :
    ContinuousOn (weight z) (Icc l r) := by
  have c : Continuous (fun x : ℝ => ‖(x : ℂ) - z‖) := by fun_prop
  exact c.continuousOn.rpow_const (fun x hx =>
    Or.inl (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (ne x hx))))

theorem weight_sum (ne : ∀ x ∈ Icc l r, (x : ℂ) ≠ z) (hk : 0 < k)
    (hl : l ≤ a) (hab : a ≤ b) (hr : b ≤ r) (s : Stretch l r k a b ξ) :
    (∫ x in a..b, weight z (ξ x)) ≤ 2 * rayCap k (r-l) := by
  have c : ContinuousOn (fun x : ℝ => ‖(ξ x : ℂ)-z‖) (Icc a b) :=
    ((Complex.continuous_ofReal.comp_continuousOn s.cont).sub continuousOn_const).norm
  obtain ⟨w, hw, low⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) c
  have upper (x : ℝ) (hx : x ∈ Icc a b) : |ξ x - ξ w| ≤ 2*‖(ξ x : ℂ)-z‖ := by
    have t : ‖(ξ w : ℂ)-z‖ ≤ ‖(ξ x : ℂ)-z‖ := low hx
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub]
    calc ‖(ξ x : ℂ) - ξ w‖ ≤ ‖(ξ x : ℂ)-z‖ + ‖z-(ξ w : ℂ)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
         _ ≤ _ := by rw [norm_sub_rev z]; linarith
  have h₁ : (∫ x in a..w, weight z (ξ x)) ≤ rayCap k (r-l) := by
    have a₁ := ray_bound (ξ := fun x => ξ (w-x)) (a := z) hk
      (sub_nonneg.mpr hw.1) (by linarith [hw.2] : w-a ≤ r-l) (by
        intro x hx
        have h : w-x ∈ Icc a b := ⟨by linarith [hx.2], by linarith [hx.1, hw.2]⟩
        linarith [(abs_le.mp (upper _ h)).1, s.sep _ h w hw (by linarith [hx.1])])
    rw [intervalIntegral.integral_comp_sub_left (fun x => weight z (ξ x)) w,
      sub_sub_cancel, sub_zero] at a₁
    exact a₁
  have h₂ : (∫ x in w..b, weight z (ξ x)) ≤ rayCap k (r-l) := by
    have a₂ := ray_bound (ξ := fun x => ξ (x+w)) (a := z) hk
      (sub_nonneg.mpr hw.2) (by linarith [hw.1] : b-w ≤ r-l) (by
        intro x hx
        have h : x+w ∈ Icc a b := ⟨by linarith [hx.1,hw.1], by linarith [hx.2]⟩
        linarith [(abs_le.mp (upper _ h)).2, s.sep w hw _ h (by linarith [hx.1])])
    rw [intervalIntegral.integral_comp_add_right (fun x => weight z (ξ x)) w,
      sub_add_cancel, zero_add] at a₂
    exact a₂
  have u : ContinuousOn (fun x => weight z (ξ x)) (Icc a b) :=
    (weight_cont ne).comp s.cont s.into
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := w)]
  · linarith
  · exact (u.mono (by rw [uIcc_of_le hw.1]; exact Icc_subset_Icc le_rfl hw.2)).intervalIntegrable
  · exact (u.mono (by rw [uIcc_of_le hw.2]; exact Icc_subset_Icc hw.1 le_rfl)).intervalIntegrable

end SlopeSelection
