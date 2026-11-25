-- SPDX-License-Identifier: Apache-2.0
import OctoberStationaryConstruction

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open YM YM.Lattice YM.RG YM.Precision YM.Exterior YM.Stationary YM.Stationary.Audience
open Filter
open scoped Topology

private theorem logarithmic_limit {s a : ℕ → ℝ} {c D : ℝ}
    (hs : Tendsto s atTop atTop) (bound : ∀ᶠ n in atTop, |a n+c*s n| ≤ D) :
    Tendsto (fun n => a n/s n) atTop (𝓝 (-c)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (g:=fun n => D/s n) (Eventually.of_forall fun _ => dist_nonneg)
  · filter_upwards [bound, hs.eventually_gt_atTop 0] with n good pos
    rw [Real.dist_eq,sub_neg_eq_add,div_add' _ _ _ pos.ne',abs_div,abs_of_pos pos]
    exact div_le_div_of_nonneg_right good pos.le
  · exact tendsto_const_nhds.div_atTop hs

/-- The pure-gauge logarithm measured directly from three Fourier modes of
    each finite-torus determinant. After choosing the block data, all torus
    sizes beyond a suitable index on each volume sequence give the same slope. -/
theorem measured_wilson_slope (G : Gauge) (h : G.Simple) (σ ε C Z τ A : ℝ)
    (hs : 0 < σ) (he : 0 < ε) (hC : 0 ≤ C) (hZ : 0 ≤ Z) (hτ : 0 < τ) (hA : 0 ≤ A)
    (L : ℕ → Side) (large : Tendsto (fun s => (L s).val) atTop atTop)
    (m : ℕ → ℕ → Side) (hm : ∀ s, Tendsto (fun k => (m s k).val) atTop atTop)
    (B : ℕ → Bed) (p : ℕ → Clip) (R : ℕ → PathData G) (Λ : ℕ → ℝ)
    (paths : ∀ s, (R s).Bounds (p s) τ A (Λ s)) (attached : ∀ s, Attached (B s) (R s))
    (strip : ∀ s, (B s).metric.strip σ C) (direct : ∀ s, (p s).direct ≤ Z)
    (floor : ∀ s n, Floor (B s) (p s) n ε C) (sworn : ∀ s k, Bid.Sworn (B s) (m s k) G)
    (i : ℕ → G.ColorIndex) :
    let sample := fun s k =>
      let P := PoleTest (p s) (R s) (inch (L s)) (n:=m s k)
      ((transverseMode P (i s) 2-2*transverseMode P (i s) 1+transverseMode P (i s) 0) /
        ((2*Real.pi/(m s k).val:ℝ):ℂ)^2).re
    ∃ α : ℕ → ℝ, (∀ s, Tendsto (sample s) atTop (𝓝 (α s))) ∧
      Tendsto (fun s => α s / Real.log (L s).val) atTop (𝓝 (-G.slopeConstant)) ∧
      ∃ k₀ : ℕ → ℕ, ∀ k : ℕ → ℕ, (∀ᶠ s in atTop, k₀ s ≤ k s) →
        Tendsto (fun s => sample s (k s) / Real.log (L s).val) atTop (𝓝 (-G.slopeConstant)) := by
  intro sample
  obtain ⟨D,_,_,_,produce⟩ := stationary_measured G h σ ε C Z τ A hs he hC hZ hτ hA
  have finite (s : ℕ) : ∃ α : ℝ, Tendsto (sample s) atTop (𝓝 α) ∧
      |α+G.slopeConstant*Real.log (L s).val| ≤ D := by
    obtain ⟨F,_,_,_,_,_,read,_,price,_⟩ := produce (L s) (m s) (hm s) _ _ _ _
      (paths s) (attached s) (strip s) (direct s) (floor s) (sworn s)
    exact ⟨alphaPay (i s) (profitable F),read (i s),price (i s)⟩
  choose α converges price using finite
  have grows := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp large)
  refine ⟨α,converges,logarithmic_limit grows (Eventually.of_forall price),?_⟩
  have atEach (s : ℕ) : ∃ k₀ : ℕ, ∀ k ≥ k₀, |sample s k-α s| ≤ 1 := by
    obtain ⟨k₀,hk⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp (converges s) 1 zero_lt_one))
    exact ⟨k₀,fun k bound => (Real.dist_eq _ _ ▸ hk k bound).le⟩
  choose k₀ close using atEach
  refine ⟨k₀, fun k admissible => logarithmic_limit (D:=1+D) grows ?_⟩
  filter_upwards [admissible] with s hk
  calc
    _ = |(sample s (k s)-α s)+(α s+G.slopeConstant*Real.log (L s).val)| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add (close s (k s) hk) (price s)

end OctoberRecovery.Stationary

#print axioms OctoberRecovery.Stationary.measured_wilson_slope
